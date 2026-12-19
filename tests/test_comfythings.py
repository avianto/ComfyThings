"""Regression and parity tests for ComfyThings.py.

Run with:
    python3 -m unittest discover -s tests -v
or with uv (to include numpy/fpzip pixel parity tests):
    uv run --with numpy --with fpzip --with certifi python3 -m unittest discover -s tests -v
"""
from __future__ import annotations

from concurrent.futures import Future
from concurrent.futures.process import BrokenProcessPool
import contextlib
import ctypes
import http.client
import importlib.util
import io
import json
import os
from pathlib import Path
import shutil
import signal
import sqlite3
import struct
import subprocess
import sys
import tempfile
import time
import tracemalloc
import unittest
from unittest import mock
import zlib

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPT_PATH = REPO_ROOT / "ComfyThings.py"

spec = importlib.util.spec_from_file_location("comfythings", SCRIPT_PATH)
ct = importlib.util.module_from_spec(spec)
sys.modules["comfythings"] = ct
spec.loader.exec_module(ct)

try:
    import numpy as np
    HAS_NUMPY = True
except ImportError:
    HAS_NUMPY = False

try:
    import fpzip
    HAS_FPZIP = True
except ImportError:
    HAS_FPZIP = False


def _make_png_chunk(kind: bytes, data: bytes) -> bytes:
    crc = zlib.crc32(data, zlib.crc32(kind)) & 0xFFFFFFFF
    return struct.pack(">I", len(data)) + kind + data + struct.pack(">I", crc)


def _minimal_png(width: int = 2, height: int = 2, bit_depth: int = 8,
                 extra_chunks: bytes = b"", trailing: bytes = b"") -> bytes:
    bpp = 3 * (bit_depth // 8)
    raw = b"".join(b"\x00" + bytes(width * bpp) for _ in range(height))
    ihdr = struct.pack(">IIBBBBB", width, height, bit_depth, 2, 0, 0, 0)
    return (
        ct.PNG_SIG
        + _make_png_chunk(b"IHDR", ihdr)
        + extra_chunks
        + _make_png_chunk(b"IDAT", zlib.compress(raw))
        + _make_png_chunk(b"IEND", b"")
        + trailing
    )


def _build_flat_table(scalars: dict, strings: dict | None = None) -> bytes:
    """Build a minimal valid FlatBuffers table for CTFlatTable tests."""
    strings = strings or {}
    max_idx = max(list(scalars.keys()) + list(strings.keys()), default=0)
    vtable_len = 4 + (max_idx + 1) * 2
    vtable = bytearray(vtable_len)
    struct.pack_into("<H", vtable, 0, vtable_len)

    # Place table body immediately after vtable.
    body = bytearray(4)  # soffset to vtable
    tail = bytearray()
    field_offsets = {}

    for idx, (fmt, val) in sorted(scalars.items()):
        size = struct.calcsize("<" + fmt)
        off = len(body)
        body.extend(struct.pack("<" + fmt, val))
        field_offsets[idx] = off

    for idx, text in sorted(strings.items()):
        encoded = text.encode("utf-8")
        slot_off = len(body)
        body.extend(b"\x00\x00\x00\x00")
        field_offsets[idx] = slot_off
        str_start = len(tail)
        tail.extend(struct.pack("<I", len(encoded)) + encoded + b"\x00")
        # Patch placeholder with offset relative to slot_off after body size is known.
        field_offsets[("str_patch", idx)] = (slot_off, str_start)

    struct.pack_into("<H", vtable, 2, len(body))
    for idx, off in field_offsets.items():
        if isinstance(idx, int):
            struct.pack_into("<H", vtable, 4 + idx * 2, off)
    for key, val in field_offsets.items():
        if isinstance(key, tuple) and key[0] == "str_patch":
            slot_off, str_start = val
            rel = (len(body) - slot_off) + str_start
            struct.pack_into("<I", body, slot_off, rel)

    root_pos = 4 + len(vtable)
    struct.pack_into("<i", body, 0, len(vtable))
    return struct.pack("<I", root_pos) + bytes(vtable) + bytes(body) + bytes(tail)


class TestParserAndGraphSafety(unittest.TestCase):
    def test_note_wrap_long_leading_spaces_terminates(self):
        line = " " * 60 + "hello world " * 5
        wrapped = ct._note_wrap(line)
        self.assertTrue(len(wrapped) >= 1)
        self.assertIn("hello", "".join(wrapped))

    def test_bounded_inflate_no_32mib_alloc(self):
        payload = zlib.compress(b"small metadata payload")
        tracemalloc.start()
        try:
            out = ct._bounded_inflate(payload)
            _, peak = tracemalloc.get_traced_memory()
        finally:
            tracemalloc.stop()
        self.assertEqual(out, b"small metadata payload")
        self.assertLess(peak, 2 * 1024 * 1024)

    def test_bounded_inflate_rejects_oversized_or_truncated(self):
        with self.assertRaises(ct.ConversionError):
            ct._bounded_inflate(zlib.compress(b"x")[:-4])  # truncated stream

    def test_scan_png_exposes_ihdr_and_skips_hash_by_default(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "test.png"
            p.write_bytes(_minimal_png(4, 3, 16))
            scan = ct.scan_png(p)
            self.assertEqual(scan["dims"], (4, 3))
            self.assertEqual(scan["ihdr"], (16, 2, 0, 0, 0))
            self.assertIsNone(scan["idat_sha256"])

    def test_scan_png_rejects_trailing_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "bad.png"
            p.write_bytes(_minimal_png(trailing=b"EXTRA"))
            with self.assertRaises(ct.ConversionError):
                ct.scan_png(p)

    def test_drawthings_json_rejects_dtd_and_handles_multiple_li(self):
        dtd_xmp = '<!DOCTYPE foo [<!ENTITY xxe "bar">]><x:xmpmeta/>'
        with self.assertRaises(ct.ConversionError):
            ct.drawthings_json({"xmp": [dtd_xmp]})
        good_json = json.dumps({"model": "m.ckpt", "sampler": "Euler"})
        multi_li = (
            '<x:xmpmeta xmlns:x="adobe:ns:meta/">'
            '<rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#">'
            '<rdf:Description xmlns:exif="http://ns.adobe.com/exif/1.0/">'
            f'<exif:UserComment><rdf:Alt><rdf:li xml:lang="x-default">{good_json}</rdf:li>'
            '<rdf:li xml:lang="en">ignored</rdf:li></rdf:Alt></exif:UserComment>'
            '</rdf:Description></rdf:RDF></x:xmpmeta>'
        )
        self.assertEqual(ct.drawthings_json({"xmp": [multi_li]})["model"], "m.ckpt")

    def test_json_text_disallows_nan(self):
        with self.assertRaises(ValueError):
            ct.json_text({"x": float("nan")})

    def test_numeric_helpers_reject_bools(self):
        with self.assertRaises(ct.ConversionError):
            ct._as_float(True, "cfg", 0, 10)
        with self.assertRaises(ct.ConversionError):
            ct._as_int(False, "steps", 0, 10)
        with self.assertRaises(ct.ConversionError):
            ct._as_int(2.5, "steps", 0, 10)

    def test_validate_graph_allows_link_id_gaps_and_rejects_negative_slots(self):
        g = ct.Graph()
        a = g.add("CheckpointLoaderSimple", "ckpt", [0, 0], [], [("MODEL", "MODEL")], {"ckpt_name": "m"})
        b = g.add("KSampler", "samp", [300, 0], [("model", "MODEL")], [], {})
        g.connect(a, "MODEL", b, "model")
        wf, api = g.finish()
        # Simulate a deleted earlier link leaving a gap in link IDs.
        wf["last_link_id"] = 5
        ct.validate_graph(wf, api)
        # Negative slot must be rejected.
        wf_bad = json.loads(json.dumps(wf))
        wf_bad["links"][0][2] = -1
        with self.assertRaises(ct.ConversionError):
            ct.validate_graph(wf_bad, api)

    def test_graph_connect_rejects_zero_node_id(self):
        g = ct.Graph()
        g.add("CheckpointLoaderSimple", "ckpt", [0, 0], [], [("MODEL", "MODEL")], {"ckpt_name": "m"})
        with self.assertRaises(ct.ConversionError):
            g.connect(0, "MODEL", 1, "model")


class TestFlatBuffersLockPublishAndTimes(unittest.TestCase):
    def test_flat_table_bounds_and_minimal_table(self):
        with self.assertRaises(ct.CTError):
            ct.CTFlatTable(b"")
        with self.assertRaises(ct.CTError):
            ct.CTFlatTable(b"\x01\x02")
        buf = _build_flat_table({0: ("q", 42)}, {8: "hello.ckpt"})
        tbl = ct.CTFlatTable(buf)
        self.assertEqual(tbl.scalar(0, "q", 0), 42)
        self.assertEqual(tbl.string(8), "hello.ckpt")

    def test_output_lock_leaves_inode_and_blocks_second_holder(self):
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp)
            with ct._ct_output_lock(dest):
                with self.assertRaises(ct.CTError):
                    with ct._ct_output_lock(dest):
                        pass

    def test_publish_temp_exfat_fallback(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / ".part.ctpart"
            dst = root / "final.png"
            src.write_bytes(b"hello")
            err = OSError(getattr(os, "EXDEV", 45), "not supported")
            err.errno = getattr(__import__("errno"), "ENOTSUP", 45)
            with mock.patch.object(ct._ct_os, "link", side_effect=err):
                ct._ct_publish_temp(src, dst, repair=False)
            self.assertEqual(dst.read_bytes(), b"hello")
            self.assertFalse(src.exists())

    @unittest.skipUnless(sys.platform == "darwin", "macOS birthtime test")
    def test_set_created_time_no_ctypes_cache_leak(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "file.bin"
            p.write_bytes(b"data")
            ts_us = 1_700_000_000_000_000
            ct._ct_set_created_time(p, ts_us, set_birthtime=True)
            libc_before = ct._CT_LIBC
            cache = ctypes._pointer_type_cache
            before = len(cache) if hasattr(cache, "__len__") else None
            for _ in range(10):
                ct._ct_set_created_time(p, ts_us, set_birthtime=True)
            self.assertIs(ct._CT_LIBC, libc_before)
            if before is not None:
                self.assertEqual(before, len(cache))


class TestCatalogWorkflowsAndCivitai(unittest.TestCase):
    def test_sdxlbase_is_supported_in_arch_and_version_identity(self):
        self.assertEqual(ct.ARCH.get("sdxlbase"), "sdxl")
        self.assertEqual(ct._ct_version_identity("sdxlbasev0.9"), "sdxl")
        self.assertEqual(ct._ct_version_identity("sdxl_base_v0.9"), "sdxl")
        self.assertEqual(ct._ct_version_identity("sdxlbase"), "sdxl")
        spec, _ = ct.model_spec("sd_xl_base_1.0_f16.ckpt")
        self.assertIsNotNone(spec)
        self.assertEqual(spec["version"], "sdxlbase")

    def test_null_v2_and_strength_do_not_crash(self):
        meta = {
            "model": "sd_xl_base_1.0_f16.ckpt", "size": "512x512",
            "seed": 1, "steps": 10, "scale": 7.0, "sampler": "Euler",
            "strength": None, "c": "a cat", "uc": None, "v2": None,
        }
        self.assertEqual(ct.generation_class(meta), "basic_text_to_image")
        item, graph = ct.one(meta, ct)
        self.assertIsNotNone(graph, item)
        wf, api = graph
        ct.validate_graph(wf, api)

    def test_layout_architecture_no_upscaler_overlap(self):
        meta = {
            "model": "sd_xl_base_1.0_f16.ckpt", "size": "512x512",
            "seed": 1, "steps": 10, "scale": 7.0, "sampler": "Euler",
            "c": "test", "uc": "",
            "v2": {"upscaler": "realesrgan_x2plus_f16.ckpt"},
        }
        wf, api, notes, status, family = ct._ct_architecture_graph(meta, (1024, 1024))
        wf, api = ct._ct_polish_workflow(wf, api, architecture_aware=True)
        # Ensure final_decode is strictly to the right of all earlier columns.
        decode = next(n for n in wf["nodes"] if n["type"] == "VAEDecode")
        samplers = [n for n in wf["nodes"] if n["type"] == "KSampler"]
        self.assertTrue(samplers)
        self.assertGreaterEqual(decode["pos"][0], samplers[0]["pos"][0] + samplers[0]["size"][0])

    def test_audio_descriptor_accepts_full_duration_count_over_fps(self):
        conn = sqlite3.connect(":memory:")
        try:
            conn.execute("CREATE TABLE tensors (name TEXT PRIMARY KEY, format INT, datatype INT, dim BLOB, data BLOB)")
            # 48 frames @ 24 fps = 2.000 s -> 96000 samples @ 48 kHz
            dim = struct.pack("<12i", 2, 96000, *([0] * 10))
            conn.execute("INSERT INTO tensors VALUES (?, 1, 16384, ?, ?)", ("audio_99", dim, b"0" * 64))
            clip = {"id": 1, "count": 48, "fps": 24.0, "width": 512, "height": 512, "audio_id": 99, "raw": b""}
            desc = ct._ct_audio_tensor_descriptor(conn, clip, load_blob=False)
        finally:
            conn.close()
        self.assertEqual(desc["rate"], 48000)
        self.assertIsNone(desc["encoded"])

    def test_civitai_lookup_preserves_exact_match_and_catches_http_exception(self):
        def fake_get_exact(url):
            return {
                "items": [{
                    "id": 123, "name": "RealisticVision", "type": "Checkpoint",
                    "modelVersions": [{
                        "id": 456, "name": "v5.1", "baseModel": "SDXL 1.0",
                        "files": [{"name": "RealisticVision_v5.1.safetensors"}],
                    }],
                }],
                "metadata": {"nextCursor": "more"},
            }

        res = ct._ct_civitai_lookup("RealisticVision_v5.1_f16.ckpt", get=fake_get_exact, max_pages=1)
        self.assertEqual(res["status"], "confirmed")
        self.assertEqual(res["calls"], 1)

        def fake_get_incomplete(url):
            raise http.client.IncompleteRead(b"partial")

        res_err = ct._ct_civitai_lookup("SomeUnknownModel_v1.0_f16.ckpt", get=fake_get_incomplete)
        self.assertEqual(res_err["status"], "error")

    def test_offline_resolver_skips_network(self):
        called = []
        r = ct._CTModelResolver(get=lambda u: called.append(u), offline=True, use_disk_cache=False)
        res = r.resolve("totally_custom_unknown_model_xyz_99.ckpt")
        self.assertEqual(res["status"], "unknown")
        self.assertEqual(called, [])


class TestFFmpegAndCli(unittest.TestCase):
    def test_ffmetadata_escaping_and_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            entries = {"workflow": '{"a":"1=2;3#4\\5\n6"}'}
            path = ct._ct_write_ffmetadata_file(Path(tmp), entries)
            try:
                content = path.read_text(encoding="utf-8")
                self.assertTrue(content.startswith(";FFMETADATA1\n"))
                self.assertIn("\\=", content)
                self.assertIn("\\;", content)
                self.assertIn("\\#", content)
                self.assertIn("\\\\", content)
                self.assertIn("\\\n", content)
            finally:
                path.unlink(missing_ok=True)

    def test_mp4_verify_one_frame_and_mkv_tick_tolerance(self):
        owner = {
            "source": ct._CT_MP4_SOURCE, "database_name": "d.sqlite3", "clip_id": 1,
            "frame_count": 1, "fps": 24.0, "mp4_width": 64, "mp4_height": 64,
            "audio_present": False, "codec": "h264", "container": "mp4",
        }
        info = {
            "format": {"tags": {"comment": "ComfyThingsMP4:" + ct.json_text(owner)}},
            "streams": [{
                "codec_type": "video", "codec_name": "h264", "width": 64, "height": 64,
                "nb_read_frames": "1", "avg_frame_rate": "0/0", "r_frame_rate": "24/1",
            }],
        }
        with mock.patch.object(ct, "_ct_ffprobe", return_value=info):
            self.assertTrue(ct._ct_mp4_verify("dummy.mp4", owner, "ffprobe"))

        owner_mkv = dict(owner, frame_count=8, container="mkv")
        info_mkv = {
            "format": {"tags": {"comment": "ComfyThingsMP4:" + ct.json_text(owner_mkv)}},
            "streams": [{
                "codec_type": "video", "codec_name": "h264", "width": 64, "height": 64,
                "nb_read_frames": "8", "avg_frame_rate": "8000/333",
            }],
        }
        with mock.patch.object(ct, "_ct_ffprobe", return_value=info_mkv):
            self.assertTrue(ct._ct_mp4_verify("dummy.mkv", owner_mkv, "ffprobe"))

    def test_cli_accepts_offline_and_jobs_and_sqlite_suffix(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "project.db"
            db.write_bytes(b"")
            a, _ = ct._ct_parse_args([str(db), "--offline", "--jobs", "2"])
            self.assertEqual(a.database, db)
            self.assertTrue(a.offline)
            self.assertEqual(a.jobs, 2)

    def test_cli_defaults_to_parallel_workers_and_fast_compression(self):
        a, _ = ct._ct_parse_args(["project.sqlite3"])
        self.assertEqual(a.jobs, min(os.cpu_count() or 1, 8))
        self.assertEqual(a.compression_level, 4)


@unittest.skipUnless(HAS_NUMPY, "numpy not installed")
class TestPngBandedParity(unittest.TestCase):
    @staticmethod
    def _ref_filter_scanline(current: bytes, previous: bytes | None, bpp: int) -> bytes:
        raw = np.frombuffer(current, dtype=np.uint8)
        up = np.frombuffer(previous, dtype=np.uint8) if previous is not None else np.zeros_like(raw)
        left = np.zeros_like(raw); left[bpp:] = raw[:-bpp]
        ul = np.zeros_like(raw); ul[bpp:] = up[:-bpp]
        best_f, best_d = 0, raw
        best_s = int(np.abs(raw.view(np.int8).astype(np.int16)).sum(dtype=np.int64))
        for k, d in ((1, raw - left), (2, raw - up),
                     (3, raw - ((left.astype(np.uint16) + up.astype(np.uint16)) >> 1).astype(np.uint8))):
            s = int(np.abs(d.view(np.int8).astype(np.int16)).sum(dtype=np.int64))
            if s < best_s:
                best_s, best_f, best_d = s, k, d
        a, b, c = left.astype(np.int16), up.astype(np.int16), ul.astype(np.int16)
        p = a + b - c
        da, db, dc = np.abs(p - a), np.abs(p - b), np.abs(p - c)
        paeth = np.where((da <= db) & (da <= dc), a, np.where(db <= dc, b, c)).astype(np.uint8)
        d = raw - paeth
        s = int(np.abs(d.view(np.int8).astype(np.int16)).sum(dtype=np.int64))
        if s < best_s:
            best_f, best_d = 4, d
        return bytes((best_f,)) + best_d.tobytes()

    def test_banded_filter_matches_reference_byte_for_byte(self):
        rng = np.random.default_rng(12345)
        for bpp in (3, 6):
            img = rng.integers(0, 256, size=(20, 17 * bpp), dtype=np.uint8)
            expected_rows = []
            prev = None
            for row in img:
                cur = row.tobytes()
                expected_rows.append(self._ref_filter_scanline(cur, prev, bpp))
                prev = cur
            actual = ct._ct_filter_band(img, None, bpp, "adaptive", np).tobytes()
            self.assertEqual(actual, b"".join(expected_rows))

    def test_write_rgb_png_roundtrip_and_nonfinite_rejection(self):
        rng = np.random.default_rng(42)
        pixels = rng.uniform(-1.0, 1.0, size=(32, 24, 3)).astype(np.float32)
        meta = {"model": "test.ckpt", "sampler": "Euler"}
        wf = {"last_node_id": 0, "last_link_id": 0, "nodes": [], "links": []}
        api = {}
        prov = {"database_name": "t.sqlite3", "seed": 1}
        with tempfile.TemporaryDirectory() as tmp:
            for depth in (8, 16):
                p = Path(tmp) / f"out_{depth}.png"
                ct._ct_write_rgb_png(p, pixels, meta, wf, api, b"rawfb", prov,
                                     bit_depth=depth, png_filter="adaptive", compression_level=6)
                scan = ct._ct_validate_export(p, prov, (24, 32), depth, meta, wf, api,
                                              deep_pixels=True, history_blob=b"rawfb")
                self.assertEqual(scan["dims"], (24, 32))
            bad = pixels.copy()
            bad[0, 0, 0] = np.nan
            with self.assertRaises(ct.CTError):
                ct._ct_write_rgb_png(Path(tmp) / "nan.png", bad, meta, wf, api, b"x", prov)


HAS_FFMPEG = bool(shutil.which("ffmpeg") and shutil.which("ffprobe"))
WIDTH, HEIGHT, FPS = 64, 48, 8.0
FIELD_FORMATS = {"long": "q", "int": "i", "uint": "I", "ushort": "H", "ubyte": "B", "float": "f"}


def _history_blob(**fields) -> bytes:
    scalars, strings = {}, {}
    for name, value in fields.items():
        index, field_type = ct._CT_HISTORY_COMPILED[name][:2]
        if field_type == "string":
            strings[index] = value
        else:
            scalars[index] = (FIELD_FORMATS[field_type], value)
    return _build_flat_table(scalars, strings)


def _tensor_reference(tensor_id=None) -> bytes:
    scalars = {5: ("i", WIDTH), 6: ("i", HEIGHT)}
    if tensor_id is not None:
        scalars[8] = ("q", tensor_id)
    return _build_flat_table(scalars)


def _frame_pixels(number: int):
    rng = np.random.default_rng(number)
    return rng.uniform(-0.9, 0.9, size=(HEIGHT, WIDTH, 3)).astype(np.float32)


def _write_project(path: Path, *, images: int = 0, frames: int = 0, empty_first_slot: bool = False) -> None:
    """Create a small Draw Things project; frames form one clip with audio."""
    conn = sqlite3.connect(path)
    conn.executescript("""
        CREATE TABLE tensorhistorynode (__pk0 INT, __pk1 INT, p BLOB, PRIMARY KEY (__pk0, __pk1));
        CREATE TABLE tensordata (__pk0 INT, __pk1 INT, __pk2 INT, p BLOB, PRIMARY KEY (__pk0, __pk1, __pk2));
        CREATE TABLE texthistorynode (__pk0 INT, __pk1 INT, p BLOB);
        CREATE TABLE clip (__pk0 INTEGER PRIMARY KEY, p BLOB);
        CREATE TABLE tensors (name TEXT PRIMARY KEY, format INT, datatype INT, dim BLOB, data BLOB);
    """)
    for number in range(images + frames):
        history = {
            "lineage": 1, "logical_time": number, "start_width": 1, "start_height": 1,
            "seed": 100 + number, "steps": 8, "guidance_scale": 5.0, "strength": 1.0,
            "model": "sd_xl_base_1.0_f16.ckpt", "sampler": 1, "text_prompt": "a cat",
            "negative_text_prompt": "", "wall_clock": 1_700_000_000_000_000 + number * 1_000_000,
        }
        if number >= images:
            history.update(clip_id=1, index_in_a_clip=number - images)
        if empty_first_slot:
            history.update(reason=1, target_image_width=WIDTH, target_image_height=HEIGHT,
                           original_image_width=WIDTH, original_image_height=HEIGHT)
            conn.execute("INSERT INTO tensordata VALUES (1, ?, 0, ?)", (number, _tensor_reference()))
        conn.execute("INSERT INTO tensorhistorynode VALUES (1, ?, ?)", (number, _history_blob(**history)))
        conn.execute("INSERT INTO tensordata VALUES (1, ?, ?, ?)",
                     (number, int(empty_first_slot), _tensor_reference(number + 1)))
        conn.execute("INSERT INTO tensors VALUES (?, 1, 16384, x'', ?)",
                     (f"tensor_history_{number + 1}", fpzip.compress(_frame_pixels(number)[None], order="C")))
    if frames:
        sample_count = int(frames / FPS * 48000)
        audio = np.sin(np.arange(2 * sample_count, dtype=np.float32) / 20).reshape(2, sample_count)
        conn.execute("INSERT INTO tensors VALUES ('audio_7', 1, 16384, ?, ?)",
                     (struct.pack("<12i", 2, sample_count, *([0] * 10)), fpzip.compress(audio, order="C")))
        conn.execute("INSERT INTO clip VALUES (1, ?)", (_build_flat_table({
            0: ("q", 1), 1: ("i", frames), 2: ("d", FPS), 3: ("i", WIDTH), 4: ("i", HEIGHT), 5: ("q", 7)}),))
    conn.commit()
    conn.close()


class DeadPool:
    def __init__(self, **_options):
        pass

    def submit(self, *_job):
        future = Future()
        future.set_exception(BrokenProcessPool("worker died"))
        return future

    def shutdown(self, **_options):
        pass


@unittest.skipUnless(HAS_NUMPY and HAS_FPZIP, "numpy and fpzip are required")
class TestEndToEndExport(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.database = self.root / "project.sqlite3"
        self.output = self.root / "out"

    def export(self, *options):
        result = subprocess.run(
            [sys.executable, str(SCRIPT_PATH), str(self.database), str(self.output),
             "--offline", "--no-progress", *options],
            capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return result.stdout

    def test_images_export_and_resume(self):
        _write_project(self.database, images=2)
        self.export("--images-only")
        self.assertEqual(len(list(self.output.glob("*.png"))), 2)
        self.assertIn("Previously exported files skipped: 2", self.export("--images-only"))

    def test_parallel_jobs_export_every_image(self):
        _write_project(self.database, images=6)
        self.export("--images-only", "--jobs", "2")
        self.assertEqual(len(list(self.output.glob("*.png"))), 6)

    def test_resume_reuses_images_saved_at_another_compression_level(self):
        _write_project(self.database, images=2)
        self.export("--images-only", "--compression-level", "9")
        before = {path: path.read_bytes() for path in self.output.glob("*.png")}
        self.assertIn("Previously exported files skipped: 2", self.export("--images-only"))
        self.assertEqual({path: path.read_bytes() for path in self.output.glob("*.png")}, before)

    def test_repair_records_the_compression_level_it_used(self):
        _write_project(self.database, images=1)
        self.export("--images-only", "--compression-level", "9")
        image = next(self.output.glob("*.png"))
        damaged = bytearray(image.read_bytes())
        damaged[damaged.index(b"IDAT") + 100] ^= 0xFF
        image.write_bytes(damaged)
        self.export("--images-only")
        self.assertEqual(ct._ct_provenance_in_file(image)["png_compression_level"], 4)
        self.assertIn("Previously exported files skipped: 1", self.export("--images-only"))

    @unittest.skipUnless(hasattr(os, "killpg"), "POSIX process groups are required")
    def test_interrupt_stops_workers_quietly_and_removes_temporary_files(self):
        _write_project(self.database, images=400)
        process = subprocess.Popen(
            [sys.executable, str(SCRIPT_PATH), str(self.database), str(self.output),
             "--offline", "--no-progress", "--images-only", "--jobs", "2"],
            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, start_new_session=True,
            # A test run started in the background would pass on an ignored SIGINT.
            preexec_fn=lambda: signal.signal(signal.SIGINT, signal.SIG_DFL))
        try:
            deadline = time.monotonic() + 60
            while len(list(self.output.glob("*.png"))) < 20 and time.monotonic() < deadline:
                time.sleep(0.01)
            os.killpg(process.pid, signal.SIGINT)
            stderr = process.communicate(timeout=60)[1]
        finally:
            if process.poll() is None:
                process.kill()
                process.communicate()
        self.assertEqual(process.returncode, 130, stderr)
        self.assertNotIn("Traceback", stderr)
        self.assertEqual(list(self.output.glob(".*.ctpart")), [])

    def test_empty_first_slot_image_is_recovered(self):
        _write_project(self.database, images=1, empty_first_slot=True)
        self.export("--images-only")
        self.assertEqual(len(list(self.output.glob("*.png"))), 1)

    def test_dead_parallel_worker_still_reaches_summary(self):
        _write_project(self.database, images=3)

        stdout = io.StringIO()
        with mock.patch.object(ct, "_CT_ProcessPoolExecutor", DeadPool), \
                contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(io.StringIO()):
            exit_code = ct.ct_main([str(self.database), str(self.output), "--offline",
                                    "--no-progress", "--images-only", "--jobs", "2"])
        self.assertEqual(exit_code, 1)
        self.assertIn("Errors: 3", stdout.getvalue())
        self.assertEqual(list(self.output.glob("*.ctpart")), [])

    @unittest.skipUnless(HAS_FFMPEG, "ffmpeg and ffprobe are required")
    def test_default_options_export_video_with_audio(self):
        _write_project(self.database, frames=6)
        self.export()
        videos = list(self.output.rglob("*.mp4"))
        self.assertEqual(len(videos), 1)
        streams = ct._ct_ffprobe(videos[0])["streams"]
        self.assertEqual(sorted(stream["codec_type"] for stream in streams), ["audio", "video"])
        self.assertIn("Previously exported MP4 files reused: 1", self.export())

    def test_video_frames_are_decoded_ahead_in_order_within_the_queue_limit(self):
        _write_project(self.database, frames=6)
        conn = ct._ct_read_only_connection(self.database)
        self.addCleanup(conn.close)
        waiting = []
        longest_queue = 0

        class LastSubmittedFirstPool:
            def submit(self, function, job):
                nonlocal longest_queue
                future = Future()
                waiting.append((future, function, job))
                longest_queue = max(longest_queue, len(waiting))
                if len(waiting) == 3:
                    while waiting:
                        done, run, arguments = waiting.pop()
                        done.set_result(run(arguments))
                return future

        for input_bits, convert in ((8, lambda pixels: ct._ct_mp4_rgb24(pixels)),
                                    (16, lambda pixels: b"".join(ct._ct_mp4_rgb48_rows(pixels)))):
            with self.subTest(input_bits=input_bits), mock.patch.object(ct, "_CT_WORKER_CONN", conn):
                jobs = [(number + 1, WIDTH, HEIGHT, input_bits) for number in range(6)]
                expected = [convert(_frame_pixels(number)) for number in range(6)]
                self.assertEqual(list(ct._ct_video_frames(conn, jobs)), expected)
                self.assertEqual(
                    list(ct._ct_video_frames(conn, jobs, LastSubmittedFirstPool(), queue_limit=3)), expected)
        self.assertEqual(longest_queue, 3)

    @unittest.skipUnless(HAS_FFMPEG, "ffmpeg and ffprobe are required")
    def test_parallel_video_matches_serial_video(self):
        _write_project(self.database, frames=6)
        for quality in ("default", "lossless"):
            decoded = []
            for jobs in ("1", "2"):
                self.output = self.root / f"{quality}-{jobs}"
                self.export("--video-quality", quality, "--jobs", jobs)
                video = next(path for path in self.output.rglob("*") if path.suffix in (".mp4", ".mkv"))
                decoded.append(subprocess.run(
                    ["ffmpeg", "-v", "error", "-i", str(video), "-map", "0:v", "-f", "rawvideo", "-"],
                    capture_output=True, check=True).stdout)
            with self.subTest(quality=quality):
                self.assertTrue(decoded[0] and decoded[0] == decoded[1], "parallel video differs")

    @unittest.skipUnless(HAS_FFMPEG, "ffmpeg and ffprobe are required")
    def test_dead_video_worker_is_reported_as_a_failed_video(self):
        _write_project(self.database, frames=6)
        stdout = io.StringIO()
        with mock.patch.object(ct, "_CT_ProcessPoolExecutor", DeadPool), \
                contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(io.StringIO()):
            exit_code = ct.ct_main([str(self.database), str(self.output), "--offline",
                                    "--no-progress", "--jobs", "2"])
        self.assertEqual(exit_code, 1)
        self.assertIn("worker died", stdout.getvalue())
        self.assertEqual(list(self.output.rglob("*.mp4")), [])

    @unittest.skipUnless(HAS_FFMPEG, "ffmpeg and ffprobe are required")
    def test_professional_video_uses_the_hevc_tag_apple_players_need(self):
        _write_project(self.database, frames=6)
        for container in ("mp4", "mov"):
            with self.subTest(container=container):
                self.output = self.root / container
                self.export("--video-quality", "professional", "--video-format", container)
                video = next(self.output.rglob("*." + container))
                stream = next(stream for stream in ct._ct_ffprobe(video)["streams"]
                              if stream["codec_type"] == "video")
                self.assertEqual(stream["codec_tag_string"], "hvc1")

    @unittest.skipUnless(HAS_FFMPEG, "ffmpeg and ffprobe are required")
    def test_lossless_video_keeps_16_bits_when_8_bit_frames_are_exported(self):
        _write_project(self.database, frames=6)
        self.export("--videos-only", "--video-quality", "lossless", "--video-export-frames")
        video = next(self.output.rglob("*.mkv"))
        decoded = subprocess.run(
            ["ffmpeg", "-v", "error", "-i", str(video), "-f", "rawvideo", "-pix_fmt", "rgb48le", "-"],
            capture_output=True, check=True).stdout
        expected = b"".join(
            band for number in range(6) for band in ct._ct_mp4_rgb48_rows(_frame_pixels(number)))
        self.assertTrue(decoded == expected, "lossless video differs from the 16-bit source")

    @unittest.skipUnless(HAS_FFMPEG, "ffmpeg and ffprobe are required")
    def test_remux_replaces_informational_workflow(self):
        def node(number, kind):
            return {"id": number, "type": kind}

        old = {"workflow": json.dumps({"nodes": [node(1, "Note")], "links": []}), "prompt": "{}"}
        new = {
            "workflow": json.dumps({"nodes": [node(1, "CreateVideo"), node(2, "SaveVideo")],
                                    "links": [[1, 1, 0, 2, 0, "VIDEO"]]}),
            "prompt": json.dumps({"1": {"class_type": "CreateVideo", "inputs": {}}}),
        }
        for extension in ("mp4", "mkv"):
            with self.subTest(extension=extension):
                video = self.root / f"clip.{extension}"
                subprocess.run(
                    ["ffmpeg", "-v", "error", "-f", "lavfi", "-i", "testsrc=size=64x48:rate=8:duration=1",
                     "-metadata", "workflow=" + old["workflow"], "-metadata", "prompt=" + old["prompt"],
                     "-metadata", "title=Keep me",
                     *(["-movflags", "use_metadata_tags"] if extension == "mp4" else []), str(video)],
                    check=True)
                status = ct._ct_video_remux_workflow(
                    video, new, "ffmpeg", "ffprobe", original_metadata=old)
                self.assertEqual(status, "workflow-upgraded")
                info = ct._ct_ffprobe(video)
                self.assertTrue(ct._ct_video_metadata_check(info, new))
                self.assertEqual(ct._ct_video_tags(info)["title"], "Keep me")


if __name__ == "__main__":
    unittest.main()
