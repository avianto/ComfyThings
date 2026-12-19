#!/usr/bin/env -S uv run --script
# /// script
# # fpzip has no prebuilt macOS wheels for Python 3.14 or later.
# requires-python = ">=3.9,<3.14"
# dependencies = ["numpy", "fpzip", "certifi"]
# ///
"""ComfyThings v1.02 — Draw Things database exporter.

Usage:
    python3 ComfyThings.py Default
    python3 ComfyThings.py Default --video-format webm
    python3 ComfyThings.py Default --videos-only
    python3 ComfyThings.py Default --video-workflows-only
    python3 ComfyThings.py --embed-existing-video-workflows ExistingVideos

Works on a copied Draw Things .sqlite3 project in read-only mode. Exports
still-image PNGs with ComfyUI workflows and, by default, MP4 videos with
embedded audio and standard ComfyUI video workflow metadata. MP4, MOV,
MKV, and WebM are available; separate workflow PNGs, frames and WAVs are optional.

Requires Python, numpy and fpzip for image export; certifi supports Civitai
HTTPS; default MP4 export additionally requires FFmpeg and ffprobe on PATH.
"""
from __future__ import annotations

import argparse as _ct_argparse
import base64 as _ct_base64
import binascii as _ct_binascii
from collections import Counter
from concurrent.futures import ProcessPoolExecutor as _CT_ProcessPoolExecutor, ThreadPoolExecutor as _CT_ThreadPoolExecutor
from contextlib import contextmanager as _ct_contextmanager
import copy
import ctypes
from datetime import datetime as _ct_datetime, timezone as _ct_timezone
import errno as _ct_errno
import functools as _ct_functools
import hashlib
import http.client as _ct_http_client
import itertools as _ct_itertools
import json
import math as _ct_math
import os as _ct_os
from pathlib import Path as _ct_Path
import re as _ct_re
import shutil as _ct_shutil
import sqlite3 as _ct_sqlite3
import ssl as _ct_ssl
import struct as _ct_struct
import subprocess as _ct_subprocess
import sys as _ct_sys
import tempfile as _ct_tempfile
import textwrap
import threading as _ct_threading
import time as _ct_time
from urllib.error import HTTPError as _CT_HTTPError, URLError as _CT_URLError
from urllib.parse import urlencode as _ct_urlencode
from urllib.request import Request as _CT_Request, urlopen as _ct_urlopen
import xml.etree.ElementTree as ET
import xml.sax.saxutils as _ct_xml_escape
import zlib as _ct_zlib

# Preserve short module aliases referenced by the shared core helpers below.
math = _ct_math
os = _ct_os
re = _ct_re
struct = _ct_struct
tempfile = _ct_tempfile
zlib = _ct_zlib
Path = _ct_Path

VERSION = "1.02"
CT_VERSION = "v" + VERSION
PNG_SIG = b"\x89PNG\r\n\x1a\n"
TEXT_TYPES = (b"tEXt", b"zTXt", b"iTXt")
XMP_KEY = "XML:com.adobe.xmp"
MAX_TEXT = 32 * 1024 * 1024
MAX_TOTAL_TEXT = 4 * MAX_TEXT
BUF = 1024 * 1024
FILETIME_EPOCH = 116444736000000000  # 100 ns ticks between 1601 and 1970

# Precompiled hot-path regexes
_CT_SUFFIX_INDEX_RE = _ct_re.compile(r'_[1-9]\d*')
_CT_DIAG_COUNT_RE = _ct_re.compile(r'stored=(\d+) requested=(\d+) .*?histories=(\d+)')
_CT_DIAG_KEY_RE = _ct_re.compile(r'lineage=(-?\d+) logical_time=(-?\d+)')
_CT_FFMPEG_FRAME_RE = _ct_re.compile(r'(?m)^frame=(\d+)')
_CT_SPACED_RE = _ct_re.compile(r'[_ .-]+')
_CT_VERSION_SUFFIX_RE = _ct_re.compile(r'(?:[_ .-]+)(?:v\d+(?:\.\d+)?|[a-z]{1,3}\d{1,2})$', _ct_re.I)

_CT_NP_CACHE = None
_CT_FPZIP_CACHE = None


def _ct_np():
    global _CT_NP_CACHE
    if _CT_NP_CACHE is None:
        import numpy as _np
        _CT_NP_CACHE = _np
    return _CT_NP_CACHE


def _ct_fpzip():
    global _CT_FPZIP_CACHE
    if _CT_FPZIP_CACHE is None:
        import fpzip as _fpz
        _CT_FPZIP_CACHE = _fpz
    return _CT_FPZIP_CACHE


SAMPLE_MAP = {
    "euler": "euler", "euler a": "euler_ancestral", "euler ancestral": "euler_ancestral",
    "heun": "heun", "plms": None,
    "lms": "lms", "ddim": "ddim", "tcd": "lcm", "lcm": "lcm",
    "dpm++ 2m": "dpmpp_2m", "dpm++ 2s a": "dpmpp_2s_ancestral",
    "dpm++ sde": "dpmpp_sde", "dpm++ 2m sde": "dpmpp_2m_sde",
    "dpm++ 3m sde": "dpmpp_3m_sde", "unipc": "uni_pc", "uni pc": "uni_pc",
    "dpm2": "dpm_2", "dpm2 a": "dpm_2_ancestral",
}


class ConversionError(Exception):
    pass


def json_text(obj):
    return json.dumps(obj, ensure_ascii=True, separators=(",", ":"), allow_nan=False)


def _text_value(tag, payload):
    """Return keyword, content from un/compressed PNG text chunks."""
    key, sep, tail = payload.partition(b"\0")
    if not sep or not 1 <= len(key) <= 79:
        return None, None
    try:
        keyword = key.decode("latin-1")
        if tag == b"tEXt":
            return keyword, tail.decode("latin-1")
        if tag == b"zTXt":
            if len(tail) < 2 or tail[0] != 0:
                return keyword, None
            return keyword, _bounded_inflate(tail[1:]).decode("latin-1")
        if tag == b"iTXt":
            if len(tail) < 2:
                return keyword, None
            flag, method = tail[:2]
            lang, sep, rest = tail[2:].partition(b"\0")
            if not sep:
                return keyword, None
            translated, sep, value = rest.partition(b"\0")
            if not sep or method != 0 or flag not in (0, 1):
                return keyword, None
            if flag:
                value = _bounded_inflate(value)
            return keyword, value.decode("utf-8")
    except (UnicodeError, zlib.error, ConversionError):
        return keyword, None
    return None, None


def _bounded_inflate(data):
    dec = zlib.decompressobj()
    raw = dec.decompress(data, MAX_TEXT + 1)
    if len(raw) > MAX_TEXT or dec.unconsumed_tail or not dec.eof:
        raise ConversionError("invalid or oversized compressed metadata")
    return raw


def scan_png(path, *, hash_idat=False):
    """Read PNG structure/check CRC without decoding or recompressing pixels."""
    chunks = []
    texts = {}
    xmp_payloads = []
    idat = hashlib.sha256() if hash_idat else None
    dimensions = None
    ihdr_info = None
    total_text_bytes = 0
    seen_idat = False
    seen_iend = False
    with open(path, "rb") as stream:
        if stream.read(8) != PNG_SIG:
            raise ConversionError("invalid PNG signature")
        while True:
            pos = stream.tell()
            header = stream.read(8)
            if not header:
                break
            if len(header) != 8:
                raise ConversionError("truncated PNG chunk header")
            length, kind = struct.unpack(">I4s", header)
            if length > 0x7FFFFFFF:
                raise ConversionError("PNG chunk exceeds specification limit")
            if not (kind.isalpha() and kind.isascii()):
                raise ConversionError("invalid PNG chunk type")
            crc = zlib.crc32(kind)
            want_text = kind in TEXT_TYPES and length <= MAX_TEXT
            direct_bytes = None
            captured = None
            if want_text:
                if length <= BUF:
                    direct_bytes = stream.read(length)
                    if len(direct_bytes) != length:
                        raise ConversionError("truncated PNG chunk data")
                    crc = zlib.crc32(direct_bytes, crc)
                else:
                    captured = bytearray()
                    remaining = length
                    while remaining:
                        part = stream.read(min(remaining, BUF))
                        if not part:
                            raise ConversionError("truncated PNG chunk data")
                        crc = zlib.crc32(part, crc)
                        captured.extend(part)
                        remaining -= len(part)
            elif kind == b"IHDR" and length == 13:
                direct_bytes = stream.read(13)
                if len(direct_bytes) != 13:
                    raise ConversionError("truncated PNG chunk data")
                crc = zlib.crc32(direct_bytes, crc)
            else:
                remaining = length
                while remaining:
                    part = stream.read(min(remaining, BUF))
                    if not part:
                        raise ConversionError("truncated PNG chunk data")
                    crc = zlib.crc32(part, crc)
                    if idat is not None and kind == b"IDAT":
                        idat.update(part)
                    remaining -= len(part)
            expected = stream.read(4)
            if len(expected) != 4:
                raise ConversionError("truncated PNG CRC")
            if struct.unpack(">I", expected)[0] != crc & 0xffffffff:
                raise ConversionError("PNG CRC mismatch: " + kind.decode("ascii"))
            keyword = None
            if want_text:
                payload = direct_bytes if direct_bytes is not None else bytes(captured)
                keyword, val = _text_value(kind, payload)
                if keyword is not None and val is not None:
                    total_text_bytes += len(val)
                    if total_text_bytes > MAX_TOTAL_TEXT:
                        raise ConversionError("aggregate PNG text metadata exceeds limit")
                    texts.setdefault(keyword, []).append(val)
                    if keyword == XMP_KEY:
                        xmp_payloads.append(val)
            if kind == b"IHDR":
                if chunks or length != 13 or direct_bytes is None:
                    raise ConversionError("invalid PNG IHDR")
                w, h, bit_depth, color_type, compression, filter_method, interlace = struct.unpack(
                    ">IIBBBBB", direct_bytes)
                if not w or not h or w > 0x7FFFFFFF or h > 0x7FFFFFFF:
                    raise ConversionError("invalid image dimensions")
                dimensions = (w, h)
                ihdr_info = (bit_depth, color_type, compression, filter_method, interlace)
            if kind == b"IDAT":
                seen_idat = True
            chunks.append((pos, 12 + length, kind, keyword))
            if kind == b"IEND":
                if length != 0:
                    raise ConversionError("invalid IEND chunk")
                seen_iend = True
                if stream.read(1):
                    raise ConversionError("unexpected data after PNG IEND")
                break
    if not dimensions or not seen_idat or not seen_iend:
        raise ConversionError("missing PNG IHDR, IDAT or IEND")
    return {"chunks": chunks, "texts": texts, "xmp": xmp_payloads,
            "dims": dimensions, "ihdr": ihdr_info,
            "idat_sha256": idat.hexdigest() if idat is not None else None}


def drawthings_json(scan):
    """Find original Draw Things JSON in XMP EXIF UserComment."""
    for item in scan["xmp"]:
        if not item:
            continue
        upper = item.upper()
        if "<!DOCTYPE" in upper or "<!ENTITY" in upper:
            continue
        try:
            root = ET.fromstring(item)
        except ET.ParseError:
            continue
        for node in root.iter():
            if node.tag == "{http://ns.adobe.com/exif/1.0/}UserComment":
                li_nodes = [el for el in node.iter("{http://www.w3.org/1999/02/22-rdf-syntax-ns#}li")]
                candidates = ([("".join(el.itertext()).strip()) for el in li_nodes]
                              if li_nodes else ["".join(node.itertext()).strip()])
                for candidate in candidates:
                    if not candidate:
                        continue
                    try:
                        value = json.loads(candidate)
                        if isinstance(value, dict) and (
                                ("model" in value and "sampler" in value) or
                                ("v2" in value and isinstance(value["v2"], dict))):
                            return value
                    except (json.JSONDecodeError, ValueError, RecursionError):
                        pass
    raise ConversionError("no Draw Things JSON in XMP exif:UserComment")


def _as_int(value, name, low, high):
    if isinstance(value, bool):
        raise ConversionError("invalid " + name)
    if isinstance(value, float) and (not math.isfinite(value) or not value.is_integer()):
        raise ConversionError("invalid " + name)
    try:
        num = int(value)
    except (TypeError, ValueError, OverflowError):
        raise ConversionError("missing/invalid " + name)
    if num < low or num > high:
        raise ConversionError("out-of-range " + name)
    return num


def _as_float(value, name, low, high):
    if isinstance(value, bool):
        raise ConversionError("invalid " + name)
    try:
        num = float(value)
    except (TypeError, ValueError, OverflowError):
        raise ConversionError("missing/invalid " + name)
    if not low <= num <= high:
        raise ConversionError("out-of-range " + name)
    return num


def sampler_mapping(label, warnings):
    if not isinstance(label, str) or not label.strip():
        raise ConversionError("Draw Things sampler is missing")
    lower = " ".join(label.lower().replace("_", " ").split())
    suffix = None
    for ending, schedule in ((" karras", "karras"), (" exponential", "exponential"),
                             (" trailing", "normal"), (" ays", "normal"),
                             (" substep", "normal")):
        if lower.endswith(ending):
            lower = lower[:-len(ending)].strip()
            suffix = ending.strip()
            scheduler = schedule
            break
    else:
        scheduler = "normal"
    core = SAMPLE_MAP.get(lower, "unsupported")
    if core is None or core == "unsupported":
        raise ConversionError("unsupported Draw Things sampler: " + label)
    if suffix in ("trailing", "ays", "substep"):
        warnings.append("Draw Things '%s' schedule has no exact KSampler counterpart; used 'normal'" % suffix)
    if lower == "tcd":
        warnings.append("TCD is approximated by ComfyUI LCM; sampler algorithms may differ")
    return core, scheduler


class Graph:
    def __init__(self):
        self.nodes, self.links, self.api = [], [], {}

    def add(self, kind, title, pos, inputs, outputs, fields, widgets=None,
            *, frontend_only=False):
        nid = len(self.nodes) + 1
        ins = [{"name": name, "type": typ, "link": None} for name, typ in inputs]
        outs = [{"name": name, "type": typ, "links": None, "slot_index": i}
                for i, (name, typ) in enumerate(outputs)]
        n = {"id": nid, "type": kind, "pos": list(pos),
             "size": [350, 110 + max(0, len(fields) - 1) * 30],
             "flags": {}, "order": nid - 1, "mode": 0,
             "inputs": ins, "outputs": outs,
             "properties": {"Node name for S&R": kind},
             "widgets_values": widgets if widgets is not None else list(fields.values())}
        n["title"] = title
        self.nodes.append(n)
        if not frontend_only:
            self.api[str(nid)] = {"inputs": dict(fields), "class_type": kind, "_meta": {"title": title}}
        return nid

    def note(self, title, body, pos):
        """Add a native canvas-only Note with content-fitted dimensions.

        Note text and its intentional blank section separators are unchanged.
        The dimensions are estimates for ComfyUI's default Note widget, not
        coordinates for the original PNG image or executable KSampler graph.
        """
        node_id = self.add("Note", title, pos, [], [], {}, [body], frontend_only=True)
        self.nodes[node_id - 1]["size"] = list(_note_size(title, body))
        return node_id

    def connect(self, src, source_name, dst, dest_name):
        if not (1 <= src <= len(self.nodes)) or not (1 <= dst <= len(self.nodes)):
            raise ConversionError("invalid graph node ID")
        if str(src) not in self.api or str(dst) not in self.api:
            raise ConversionError("cannot connect frontend-only graph node")
        source = self.nodes[src-1]
        target = self.nodes[dst-1]
        outs = [i for i, o in enumerate(source["outputs"]) if o["name"] == source_name]
        ins = [i for i, o in enumerate(target["inputs"]) if o["name"] == dest_name]
        if len(outs) != 1 or len(ins) != 1:
            raise AssertionError("invalid graph port")
        o, i = outs[0], ins[0]
        typ = source["outputs"][o]["type"]
        if target["inputs"][i]["type"] != typ:
            raise AssertionError("mismatched graph socket type")
        if target["inputs"][i]["link"] is not None:
            raise AssertionError("duplicate graph connection")
        link_id = len(self.links) + 1
        self.links.append([link_id, src, o, dst, i, typ])
        source["outputs"][o]["links"] = (source["outputs"][o]["links"] or []) + [link_id]
        target["inputs"][i]["link"] = link_id
        self.api[str(dst)]["inputs"][dest_name] = [str(src), o]

    def finish(self):
        workflow = {"last_node_id": len(self.nodes), "last_link_id": len(self.links),
                    "nodes": self.nodes, "links": self.links, "groups": [],
                    "config": {}, "extra": {"ds": {"scale": 0.75, "offset": [60, 80]}},
                    "version": 0.4}
        validate_graph(workflow, self.api)
        return workflow, self.api


class VideoGraph(Graph):
    """Shared video graph components; architecture adapters supply topology."""

    def prompt_pair(self, encoder_id, positive_text, negative_text, positive_pos,
                    negative_pos, *, positive_title='Positive prompt',
                    negative_title='Negative prompt'):
        pos = self.add('CLIPTextEncode', positive_title, positive_pos,
                       [('clip', 'CLIP')], [('CONDITIONING', 'CONDITIONING')],
                       {'text': positive_text})
        neg = self.add('CLIPTextEncode', negative_title, negative_pos,
                       [('clip', 'CLIP')], [('CONDITIONING', 'CONDITIONING')],
                       {'text': negative_text})
        self.connect(encoder_id, 'CLIP', pos, 'clip')
        self.connect(encoder_id, 'CLIP', neg, 'clip')
        return pos, neg

    def video_output(self, frames_id, fps, video_pos, save_pos, *, audio_id=None,
                     video_title='Create video with original FPS',
                     save_title='Save generated video', save_format='auto',
                     save_has_output=True):
        created = self.add('CreateVideo', video_title, video_pos,
                           [('images', 'IMAGE'), ('audio', 'AUDIO')],
                           [('VIDEO', 'VIDEO')], {'fps': fps})
        self.connect(frames_id, 'IMAGE', created, 'images')
        if audio_id is not None:
            self.connect(audio_id, 'Audio', created, 'audio')
        saved = self.add('SaveVideo', save_title, save_pos,
                         [('video', 'VIDEO')],
                         [('video', 'VIDEO')] if save_has_output else [],
                         {'filename_prefix': 'video/ComfyUI',
                          'format': save_format, 'codec': 'auto'})
        self.connect(created, 'VIDEO', saved, 'video')
        return saved


def _ct_video_source_configuration(meta, clip, resolution):
    """Normalize Draw Things generation fields once for video template adapters.

    The preserved metadata is authoritative for settings; the stored clip is
    authoritative for dimensions, FPS, and frame count. No pixel data is read.
    """
    if not isinstance(meta, dict) or not isinstance(clip, dict):
        raise CTError('video generation metadata is missing')
    try:
        for key in ('width', 'height', 'count'):
            if isinstance(clip[key], bool):
                raise CTError('invalid source video configuration')
        for key in ('seed', 'steps'):
            if isinstance(meta[key], bool):
                raise CTError('invalid source video configuration')
        if isinstance(clip['fps'], bool) or isinstance(meta['scale'], bool):
            raise CTError('invalid source video configuration')
        width, height, length = (int(clip[key]) for key in ('width', 'height', 'count'))
        fps = float(clip['fps'])
        seed = int(meta['seed'])
        steps = int(meta['steps'])
        guidance = float(meta['scale'])
    except (KeyError, ValueError, TypeError, OverflowError) as exc:
        raise CTError('invalid source video configuration') from exc
    if (not 0 < width <= CT_MAX_DIMENSION or
            not 0 < height <= CT_MAX_DIMENSION or
            not 0 < length <= 1_000_000 or
            not _ct_math.isfinite(fps) or not 0 < fps < 10_000 or
            not 0 <= seed < (1 << 64) or not 0 < steps <= 100_000 or
            not _ct_math.isfinite(guidance) or not 0 <= guidance <= 1000):
        raise CTError('source video configuration is outside accepted bounds')
    return {'meta': meta, 'clip': clip, 'resolution': resolution,
            'model': str(meta.get('model') or ''),
            'positive': str(meta.get('c') or ''),
            'negative': str(meta.get('uc') or ''),
            'sampler': str(meta.get('sampler') or ''),
            'width': width, 'height': height, 'length': length, 'fps': fps,
            'seed': seed, 'steps': steps, 'guidance': guidance}


def _ct_explicit_video_task(meta):
    """Accept only explicit generation-task metadata, never an inferred image.

    A checkpoint not naming its task is not evidence that I2V was performed.
    """
    sources = [meta]
    if isinstance(meta.get('v2'), dict):
        sources.append(meta['v2'])
    keys = ('videoTask', 'video_task', 'videoGenerationTask',
            'video_generation_task', 'generationTask', 'generation_task')
    seen = set()
    for source in sources:
        for key in keys:
            value = source.get(key)
            if not isinstance(value, str):
                continue
            task = value.casefold().strip().replace('-', '_').replace(' ', '_')
            if task in ('i2v', 'image_to_video', 'image2video'):
                seen.add('i2v')
            elif task in ('t2v', 'text_to_video', 'text2video'):
                seen.add('t2v')
    return next(iter(seen)) if len(seen) == 1 else None


def validate_graph(w, a):
    ns = {n["id"]: n for n in w["nodes"]}
    if len(ns) != len(w["nodes"]):
        raise ConversionError("bad graph IDs")
    last_node_id = w.get("last_node_id")
    if isinstance(last_node_id, bool) or not isinstance(last_node_id, int) or last_node_id < 0:
        raise ConversionError("bad graph last_node_id")
    if any(isinstance(i, bool) or not isinstance(i, int) or not (1 <= i <= last_node_id) for i in ns):
        raise ConversionError("bad graph IDs")
    last_link_id = w.get("last_link_id")
    if isinstance(last_link_id, bool) or not isinstance(last_link_id, int) or last_link_id < 0:
        raise ConversionError("bad graph last_link_id")
    links = {ln[0]: ln for ln in w["links"]}
    if len(links) != len(w["links"]):
        raise ConversionError("duplicate graph link IDs")
    if any(isinstance(lid, bool) or not isinstance(lid, int) or not (1 <= lid <= last_link_id) for lid in links):
        raise ConversionError("bad graph link IDs")
    if set(a) != {str(i) for i in ns if ns[i]["type"] != "Note"}:
        raise ConversionError("API graph node mismatch")
    for node in ns.values():
        if node["type"] == "Note" and (node["inputs"] or node["outputs"]):
            raise ConversionError("informational Note has executable sockets")
    if not a and (not ns or any(node["type"] != "Note" for node in ns.values())):
        raise ConversionError("informational workflow must contain only Note nodes")
    expected_api_links = set()
    for link in links.values():
        lid, source, outslot, target, inslot, typ = link
        if source not in ns or target not in ns:
            raise ConversionError("broken node link")
        if (isinstance(outslot, bool) or not isinstance(outslot, int) or outslot < 0 or
                isinstance(inslot, bool) or not isinstance(inslot, int) or inslot < 0):
            raise ConversionError("broken node port")
        try:
            src = ns[source]["outputs"][outslot]
            dst = ns[target]["inputs"][inslot]
        except IndexError:
            raise ConversionError("broken node port")
        if src["type"] != typ or dst["type"] != typ or lid not in (src["links"] or []) or dst["link"] != lid:
            raise ConversionError("inconsistent graph link")
        target_entry = a.get(str(target))
        if not isinstance(target_entry, dict) or not isinstance(target_entry.get("inputs"), dict):
            raise ConversionError("API node inputs invalid")
        if target_entry["inputs"].get(dst["name"]) != [str(source), outslot]:
            raise ConversionError("API link does not match canvas")
        expected_api_links.add((str(target), dst["name"], str(source), outslot))
    for nid, entry in a.items():
        if not isinstance(entry, dict) or not isinstance(entry.get("inputs"), dict):
            raise ConversionError("API node inputs invalid")
        for in_name, val in entry["inputs"].items():
            if (isinstance(val, list) and len(val) == 2 and
                    isinstance(val[0], str) and isinstance(val[1], int) and not isinstance(val[1], bool)):
                if (nid, in_name, val[0], val[1]) not in expected_api_links:
                    raise ConversionError("API link missing from canvas")



# Canvas Note sizing and wrapping helpers.
NOTE_LINE_WIDTH = 54  # Wrap for compact columns, without omitting information.
NOTE_MIN_WIDTH = 270
NOTE_MAX_WIDTH = 445
NOTE_BODY_CHAR_WIDTH = 7.0  # Conservative monospace text width in canvas units.
NOTE_TITLE_CHAR_WIDTH = 7.7
NOTE_SIDE_PADDING = 38
NOTE_MIN_HEIGHT = 80
NOTE_HEIGHT_BASE = 44  # Title bar and compact text-widget padding.
NOTE_LINE_HEIGHT = 15  # Estimated ComfyUI default Note textarea line pitch.

def _note_size(title, body):
    """Return (width, height) using the visible lines rather than fixed size.

    Title and body have different font metrics. Clamp to predictable limits,
    while _note_wrap makes the body fit the maximum text line width.
    """
    lines = body.splitlines() or [""]
    widest = max(len(line) for line in lines)
    width = max(NOTE_MIN_WIDTH,
                min(NOTE_MAX_WIDTH, round(max(
                    widest * NOTE_BODY_CHAR_WIDTH,
                    len(title) * NOTE_TITLE_CHAR_WIDTH) + NOTE_SIDE_PADDING)))
    height = max(NOTE_MIN_HEIGHT, NOTE_HEIGHT_BASE + len(lines) * NOTE_LINE_HEIGHT)
    return width, height


def _note_wrap(line):
    """Wrap long *display* lines; all source values stay verbatim in PNG XMP."""
    if len(line) <= NOTE_LINE_WIDTH:
        return [line]
    leading = len(line) - len(line.lstrip(" "))
    prefix = " " * min(max(leading, 3), NOTE_LINE_WIDTH // 2)
    # A long individual metadata value may contain no word breaks (e.g. JSON).
    return textwrap.wrap(line, width=NOTE_LINE_WIDTH,
                         subsequent_indent=prefix,
                         break_long_words=True, break_on_hyphens=False,
                         replace_whitespace=False, drop_whitespace=False) or [line]


# Native Windows FILETIME handling is essential: os.utime alone may not preserve
# all three Explorer dates, especially creation time.
if os.name == "nt":
    from ctypes import wintypes

    class FILETIME(ctypes.Structure):
        _fields_ = [("dwLowDateTime", wintypes.DWORD), ("dwHighDateTime", wintypes.DWORD)]

    k32 = ctypes.WinDLL("kernel32", use_last_error=True)
    _create = k32.CreateFileW
    _create.argtypes = [wintypes.LPCWSTR, wintypes.DWORD, wintypes.DWORD,
                        wintypes.LPVOID, wintypes.DWORD, wintypes.DWORD, wintypes.HANDLE]
    _create.restype = wintypes.HANDLE
    _get = k32.GetFileTime
    _get.argtypes = [wintypes.HANDLE, ctypes.POINTER(FILETIME), ctypes.POINTER(FILETIME), ctypes.POINTER(FILETIME)]
    _get.restype = wintypes.BOOL
    _set = k32.SetFileTime
    _set.argtypes = [wintypes.HANDLE, ctypes.POINTER(FILETIME), ctypes.POINTER(FILETIME), ctypes.POINTER(FILETIME)]
    _set.restype = wintypes.BOOL
    _close = k32.CloseHandle
    _close.argtypes = [wintypes.HANDLE]
    _close.restype = wintypes.BOOL

    def _native_times(path, times=None):
        handle = _create(str(path), 0x180 if times is not None else 0x80,
                         7, None, 3, 0, None)
        if not handle or handle == ctypes.c_void_p(-1).value:
            raise OSError(0, "CreateFileW failed for timestamps", str(path), ctypes.get_last_error())
        try:
            if times is None:
                buf = [FILETIME() for _ in range(3)]
                if not _get(handle, *(ctypes.byref(x) for x in buf)):
                    raise OSError(0, "GetFileTime failed", str(path), ctypes.get_last_error())
                return tuple((x.dwHighDateTime << 32) | x.dwLowDateTime for x in buf)
            buf = [FILETIME(t & 0xffffffff, t >> 32) for t in times]
            if not _set(handle, *(ctypes.byref(x) for x in buf)):
                raise OSError(0, "SetFileTime failed", str(path), ctypes.get_last_error())
        finally:
            _close(handle)



# --- Draw Things SQLite project export engine ---
CT_MAX_DIMENSION = 32768
CT_SAFE_TOTAL_PIXELS = 180_000_000

# The indexes and defaults below follow Draw Things' published tensor_history.fbs.
# Field positions matter: changing a schema index silently corrupts conversions.
HISTORY_FIELDS = '''
lineage:long
logical_time:long
start_width:ushort
start_height:ushort
seed:uint
steps:uint
guidance_scale:float
strength:float
model:string
tensor_id:long
mask_id:long
wall_clock:long
text_edits:long=-1
text_lineage:long=-1
batch_size:uint=1
sampler:ubyte
hires_fix:bool=false
hires_fix_start_width:ushort
hires_fix_start_height:ushort
hires_fix_strength:float=0.7
upscaler:string
scale_factor:ushort=1
depth_map_id:long
generated:bool=true
image_guidance_scale:float=1.5
seed_mode:ubyte
clip_skip:uint=1
controls:[Control]
scribble_id:long
pose_id:long
loras:[LoRA]
color_palette_id:long
mask_blur:float
custom_id:long
face_restoration:string
decode_with_attention:bool=true
hires_fix_decode_with_attention:bool=true
clip_weight:float=1
negative_prompt_for_image_prior:bool=true
image_prior_steps:uint=5
data_stored:int
preview_id:long
content_offset_x:int
content_offset_y:int
scale_factor_by_120:int=120
refiner_model:string
original_image_height:uint
original_image_width:uint
crop_top:int
crop_left:int
target_image_height:uint
target_image_width:uint
aesthetic_score:float
negative_aesthetic_score:float
zero_negative_prompt:bool=false
refiner_start:float
negative_original_image_height:uint
negative_original_image_width:uint
shuffle_data_stored:int
fps_id:uint=5
motion_bucket_id:uint=127
cond_aug:float=0.02
start_frame_cfg:float=1.0
num_frames:uint=14
mask_blur_outset:int
sharpness:float
shift:float=1.0
stage_2_steps:uint=10
stage_2_cfg:float=1.0
stage_2_shift:float=1.0
tiled_decoding:bool=false
decoding_tile_width:ushort=10
decoding_tile_height:ushort=10
decoding_tile_overlap:ushort=2
stochastic_sampling_gamma:float=0.3
preserve_original_after_inpaint:bool=true
tiled_diffusion:bool=false
diffusion_tile_width:ushort=16
diffusion_tile_height:ushort=16
diffusion_tile_overlap:ushort=2
upscaler_scale_factor:ubyte
script_session_id:ulong
t5_text_encoder:bool=true
separate_clip_l:bool=false
clip_l_text:string
separate_open_clip_g:bool=false
open_clip_g_text:string
speed_up_with_guidance_embed:bool=true
guidance_embed:float=3.5
resolution_dependent_shift:bool=true
profile_data:[ubyte]
tea_cache_start:int=5
tea_cache_end:int=-1
tea_cache_threshold:float=0.06
tea_cache:bool=false
separate_t5:bool=false
t5_text:string
tea_cache_max_skip_steps:int=3
text_prompt:string
negative_text_prompt:string
clip_id:long=-1
index_in_a_clip:int
causal_inference_enabled:bool=false
causal_inference:int=3
causal_inference_pad:int
cfg_zero_star:bool=false
cfg_zero_init_steps:int
generation_time:double
reason:int
compression_artifacts:ubyte
compression_artifacts_quality:float=43.1
audio:bool=false
color_calibration:ubyte
expand_prompt_to_json:bool=false
shift_for_audio:float=3.0
uses_sol_attention:bool=false
sol_attention_start:int=2
sol_attention_tau:float=0.5
'''.strip()

LO_RA_FIELDS = 'file:string\nweight:float=0.6\nmode:ubyte'.splitlines()
CONTROL_FIELDS = '''file:string
weight:float=1
guidance_start:float
guidance_end:float=1
no_prompt:bool=false
global_average_pooling:bool=true
down_sampling_rate:float=1
control_mode:ubyte
target_blocks:[string]
input_override:ubyte'''.splitlines()


def _ct_parse_fields(lines):
    f = {}
    for idx, line in enumerate(lines):
        if '=' in line:
            left, default = line.strip().split('=', 1)
        else:
            left, default = line.strip(), None
        name, typ = left.split(':', 1)
        f[name] = (idx, typ, default)
    return f


_CT_HISTORY_SPEC = _ct_parse_fields(HISTORY_FIELDS.splitlines())
_CT_LORA_SPEC = _ct_parse_fields(LO_RA_FIELDS)
_CT_CONTROL_SPEC = _ct_parse_fields(CONTROL_FIELDS)

_CT_TYPES = {
    'bool': ('?', False), 'byte': ('b', 0), 'ubyte': ('B', 0),
    'short': ('h', 0), 'ushort': ('H', 0), 'int': ('i', 0),
    'uint': ('I', 0), 'long': ('q', 0), 'ulong': ('Q', 0),
    'float': ('f', 0.0), 'double': ('d', 0.0),
}
_CT_STRUCT_CACHE = {typ: _ct_struct.Struct('<' + fmt) for typ, (fmt, _) in _CT_TYPES.items()}
_CT_FMT_STRUCT_CACHE = {fmt: _ct_struct.Struct('<' + fmt) for fmt, _ in _CT_TYPES.values()}


def _ct_compile_spec(spec):
    compiled = {}
    for name, (idx, typ, default_text) in spec.items():
        if typ in _CT_TYPES:
            packer = _CT_STRUCT_CACHE[typ]
            _, default = _CT_TYPES[typ]
            if default_text is not None:
                if typ == 'bool':
                    default = default_text == 'true'
                elif typ in ('float', 'double'):
                    default = float(default_text)
                else:
                    default = int(default_text)
            compiled[name] = (idx, typ, packer, default)
        else:
            compiled[name] = (idx, typ, None, None)
    return compiled


_CT_HISTORY_COMPILED = _ct_compile_spec(_CT_HISTORY_SPEC)
_CT_LORA_COMPILED = _ct_compile_spec(_CT_LORA_SPEC)
_CT_CONTROL_COMPILED = _ct_compile_spec(_CT_CONTROL_SPEC)
_CT_U32_STRUCT = _ct_struct.Struct('<I')
_CT_I32_STRUCT = _ct_struct.Struct('<i')
_CT_U16_STRUCT = _ct_struct.Struct('<H')
_CT_II_STRUCT = _ct_struct.Struct('<ii')


class CTError(Exception):
    pass


class CTFlatTable:
    """Strict read-only FlatBuffers table reader, including vectors of tables."""
    def __init__(self, buf, absolute=None):
        if not isinstance(buf, (bytes, bytearray, memoryview)) or len(buf) < 4:
            raise CTError('invalid FlatBuffers buffer')
        self.buf = buf
        self.pos = _CT_U32_STRUCT.unpack_from(buf, 0)[0] if absolute is None else absolute
        if not (0 <= self.pos <= len(buf) - 4):
            raise CTError('invalid FlatBuffers table location')
        self.vtable = self.pos - _CT_I32_STRUCT.unpack_from(buf, self.pos)[0]
        if self.vtable < 0 or self.vtable + 4 > len(buf):
            raise CTError('invalid FlatBuffers vtable')
        self.vlength = _CT_U16_STRUCT.unpack_from(buf, self.vtable)[0]
        if self.vlength < 4 or self.vtable + self.vlength > len(buf):
            raise CTError('invalid FlatBuffers vtable size')

    def _offset(self, index):
        where = self.vtable + 4 + index * 2
        if where + 2 > self.vtable + self.vlength:
            return None
        relative = _CT_U16_STRUCT.unpack_from(self.buf, where)[0]
        if not relative:
            return None
        target = self.pos + relative
        if target < 0 or target >= len(self.buf):
            raise CTError('invalid FlatBuffers field offset')
        return target

    def scalar(self, index, fmt, default=0):
        off = self._offset(index)
        if off is None:
            return default
        packer = _CT_FMT_STRUCT_CACHE.get(fmt) or _ct_struct.Struct('<' + fmt)
        if off + packer.size > len(self.buf):
            raise CTError('truncated FlatBuffers scalar field')
        return packer.unpack_from(self.buf, off)[0]

    def _indirect(self, index):
        at = self._offset(index)
        if at is None:
            return None
        if at + 4 > len(self.buf):
            raise CTError('truncated FlatBuffers offset')
        target = at + _CT_U32_STRUCT.unpack_from(self.buf, at)[0]
        if target < 0 or target + 4 > len(self.buf):
            raise CTError('invalid FlatBuffers indirect offset')
        return target

    def string(self, index):
        at = self._indirect(index)
        if at is None:
            return None
        count = _CT_U32_STRUCT.unpack_from(self.buf, at)[0]
        if count > len(self.buf) - at - 4:
            raise CTError('invalid FlatBuffers string length')
        try:
            return bytes(self.buf[at + 4:at + 4 + count]).decode('utf-8')
        except UnicodeDecodeError as exc:
            raise CTError('invalid UTF-8 in FlatBuffers string') from exc

    def vector(self, index, elem_size=1):
        at = self._indirect(index)
        if at is None:
            return None
        count = _CT_U32_STRUCT.unpack_from(self.buf, at)[0]
        if count * elem_size > len(self.buf) - at - 4:
            raise CTError('invalid FlatBuffers vector length')
        return at + 4, count

    def get(self, field_name, spec=_CT_HISTORY_COMPILED):
        if spec is _CT_HISTORY_SPEC:
            spec = _CT_HISTORY_COMPILED
        elif spec is _CT_LORA_SPEC:
            spec = _CT_LORA_COMPILED
        elif spec is _CT_CONTROL_SPEC:
            spec = _CT_CONTROL_COMPILED
        idx, typ, packer, default = spec[field_name]
        if packer is not None:
            off = self._offset(idx)
            if off is None:
                return default
            if off + packer.size > len(self.buf):
                raise CTError('truncated FlatBuffers scalar field')
            return packer.unpack_from(self.buf, off)[0]
        if typ == 'string':
            return self.string(idx)
        if typ == '[ubyte]':
            v = self.vector(idx, 1)
            return None if v is None else self.buf[v[0]:v[0] + v[1]]
        if typ == '[string]':
            v = self.vector(idx, 4)
            if v is None:
                return []
            at, n = v
            if n > 10000:
                raise CTError('unreasonably large string vector')
            out = []
            buf_len = len(self.buf)
            for i in range(n):
                pos = at + i * 4
                dest = pos + _CT_U32_STRUCT.unpack_from(self.buf, pos)[0]
                if dest + 4 > buf_len:
                    raise CTError('invalid FlatBuffers string vector offset')
                size = _CT_U32_STRUCT.unpack_from(self.buf, dest)[0]
                if size > buf_len - dest - 4:
                    raise CTError('invalid FlatBuffers string vector length')
                try:
                    out.append(bytes(self.buf[dest + 4:dest + 4 + size]).decode('utf-8'))
                except UnicodeDecodeError as exc:
                    raise CTError('invalid UTF-8 in FlatBuffers string vector') from exc
            return out
        if typ in ('[LoRA]', '[Control]'):
            spec2 = _CT_LORA_COMPILED if typ == '[LoRA]' else _CT_CONTROL_COMPILED
            v = self.vector(idx, 4)
            if v is None:
                return []
            at, n = v
            if n > 10000:
                raise CTError('unreasonably large nested vector')
            out = []
            for i in range(n):
                pos = at + 4 * i
                node = CTFlatTable(self.buf, pos + _CT_U32_STRUCT.unpack_from(self.buf, pos)[0])
                out.append({name: node.get(name, spec2) for name in spec2})
            return out
        raise CTError('unsupported FlatBuffers field type: ' + str(typ))

    def dump(self):
        return {name: self.get(name, _CT_HISTORY_COMPILED) for name in _CT_HISTORY_COMPILED}


_CT_SAMPLERS = (
    'DPM++ 2M Karras', 'Euler Ancestral', 'DDIM', 'PLMS', 'DPM++ SDE Karras',
    'UniPC', 'LCM', 'Euler A Substep', 'DPM++ SDE Substep', 'TCD',
    'Euler A Trailing', 'DPM++ SDE Trailing', 'DPM++ 2M AYS', 'Euler A AYS',
    'DPM++ SDE AYS', 'DPM++ 2M Trailing', 'DDIM Trailing', 'UniPC Trailing',
    'UniPC AYS', 'TCD Trailing',
)
_CT_SEED_MODES = ('Legacy', 'Torch CPU Compatible', 'Scale Alike', 'NVIDIA GPU Compatible')
_CT_COMPRESSIONS = ('disabled', 'h264', 'h265', 'jpeg')
_CT_LORA_MODES = ('all', 'base', 'refiner')
_CT_COLOR_CAL = ('none', 'lab')
_CT_INPUT_TYPES = ('unspecified', 'custom', 'depth', 'canny', 'scribble', 'pose', 'normalbae', 'color', 'lineart', 'softedge', 'seg', 'inpaint', 'ip2p', 'shuffle', 'mlsd', 'tile', 'blur', 'lowquality', 'gray')
_CT_CONTROL_MODES = ('balanced', 'prompt', 'control')


def _ct_enum(labels, n, fallback):
    return labels[n] if isinstance(n, int) and 0 <= n < len(labels) else fallback


def _ct_camel(name):
    words = name.split('_')
    return words[0] + ''.join(s.capitalize() for s in words[1:])


def _ct_history_metadata(h, prompt, negative, *, recovered_prompt=False):
    """Build DT-compatible config from raw history record, not DTM export metadata.

    No unavailable field is guessed. Changes in the upstream schema must be
    validated with native DT exports before expanding this mapping.
    """
    get = h.__getitem__
    width, height = int(get('start_width'))*64, int(get('start_height'))*64
    if not (width and height):
        raise CTError('image-history generation dimensions unavailable')
    v2 = {}
    # Fields where simple snake_case -> camelCase agrees with DT's serialized XMP.
    names = '''aesthetic_score batch_size causal_inference causal_inference_pad
    cfg_zero_init_steps cfg_zero_star clip_l_text clip_skip clip_weight crop_left crop_top
    guidance_embed guidance_scale hires_fix hires_fix_strength image_guidance_scale
    image_prior_steps mask_blur mask_blur_outset model negative_aesthetic_score
    negative_original_image_height negative_original_image_width negative_prompt_for_image_prior
    num_frames original_image_height original_image_width preserve_original_after_inpaint
    refiner_start resolution_dependent_shift sampler seed seed_mode separate_clip_l
    separate_open_clip_g separate_t5 sharpness shift speed_up_with_guidance_embed
    steps stochastic_sampling_gamma strength t5_text_encoder target_image_height
    target_image_width tea_cache tea_cache_end tea_cache_max_skip_steps tea_cache_start
    tea_cache_threshold tiled_decoding tiled_diffusion upscaler upscaler_scale_factor
    zero_negative_prompt color_calibration expand_prompt_to_json shift_for_audio
    uses_sol_attention sol_attention_start sol_attention_tau fps_id motion_bucket_id
    cond_aug start_frame_cfg refiner_model compression_artifacts compression_artifacts_quality'''.split()
    for name in names:
        value = get(name)
        if value is None:
            continue
        if name == 'fps_id': name = 'fps'
        if name == 'motion_bucket_id': name = 'motionScale'
        if name == 'cond_aug': name = 'guidingFrameNoise'
        if name == 'start_frame_cfg': name = 'startFrameGuidance'
        if name == 'compression_artifacts':
            value = _ct_enum(_CT_COMPRESSIONS, value, str(value))
        if name == 'color_calibration':
            value = _ct_enum(_CT_COLOR_CAL, value, str(value))
        v2[_ct_camel(name)] = value
    v2['width'] = width
    v2['height'] = height
    v2['batchCount'] = 1
    v2['id'] = 0
    v2['hiresFixWidth'] = int(get('hires_fix_start_width')) * 64
    v2['hiresFixHeight'] = int(get('hires_fix_start_height')) * 64
    # In the database these tiling fields represent 64-pixel units.
    for base in ('decoding_tile_width', 'decoding_tile_height', 'decoding_tile_overlap',
                 'diffusion_tile_width', 'diffusion_tile_height', 'diffusion_tile_overlap'):
        v2[_ct_camel(base)] = int(get(base)) * 64
    v2['stage2Steps'] = get('stage_2_steps')
    v2['stage2Guidance'] = get('stage_2_cfg')
    v2['stage2Shift'] = get('stage_2_shift')
    for name in ('upscaler','face_restoration','refiner_model','clip_l_text','open_clip_g_text','t5_text'):
        if get(name) is not None:
            v2[_ct_camel(name)] = get(name)
    # Only write a nonzero state if recording explicitly says causal inference
    # enabled. Do not translate an absent/unused v2 field into a video warning.
    if not get('causal_inference_enabled'):
        v2['causalInference'] = 0
    loras = []
    for item in get('loras'):
        if not item.get('file'):
            continue
        loras.append({'file': item['file'], 'weight': item['weight'],
                      'mode': _ct_enum(_CT_LORA_MODES, item['mode'], str(item['mode']))})
    v2['loras'] = loras
    # Native DT v2 JSON serializes float32 settings to about seven decimal
    # places. Preserve raw precision in the retained source FlatBuffers blob.
    for entry in v2['loras']:
        entry['weight'] = round(entry['weight'], 7)
    for key in ('hiresFixStrength', 'refinerStart', 'shift', 'strength', 'teaCacheThreshold'):
        if key in v2:
            v2[key] = round(v2[key], 7)
    controls = []
    for item in get('controls'):
        controls.append({
            'file': item['file'], 'weight': item['weight'],
            'guidanceStart': item['guidance_start'], 'guidanceEnd': item['guidance_end'],
            'noPrompt': item['no_prompt'], 'globalAveragePooling': item['global_average_pooling'],
            'downSamplingRate': item['down_sampling_rate'],
            'controlImportance': _ct_enum(_CT_CONTROL_MODES, item['control_mode'], str(item['control_mode'])),
            'targetBlocks': item['target_blocks'],
            'inputOverride': _ct_enum(_CT_INPUT_TYPES, item['input_override'], str(item['input_override'])),
        })
    v2['controls'] = controls
    if get('upscaler'):
        v2['upscaler'] = get('upscaler')
    if get('face_restoration'):
        v2['faceRestoration'] = get('face_restoration')
    if get('refiner_model'):
        v2['refinerModel'] = get('refiner_model')
    raw_profile = get('profile_data')
    try:
        profile = json.loads(raw_profile.decode('utf-8')) if raw_profile else None
    except (ValueError, UnicodeError) as exc:
        raise CTError('corrupt processing profile in history') from exc
    sampler_index = get('sampler')
    sampler = _ct_enum(_CT_SAMPLERS, sampler_index, 'Unknown Draw Things sampler ' + str(sampler_index))
    seed_mode = _ct_enum(_CT_SEED_MODES, get('seed_mode'), 'Unknown seed mode')
    result = {
        'c': prompt.rstrip(), 'uc': negative.rstrip(), 'model': get('model'), 'size': f'{width}x{height}',
        'steps': get('steps'), 'seed': get('seed'), 'scale': get('guidance_scale'),
        'strength': get('strength'), 'sampler': sampler, 'seed_mode': seed_mode,
        'v2': v2,
    }
    if profile is not None:
        result['profile'] = profile
    if get('hires_fix'):
        result['hires_fix'] = True
        result['first_stage_size'] = f"{v2['hiresFixWidth']}x{v2['hiresFixHeight']}"
        result['second_stage_strength'] = get('hires_fix_strength')
    if get('upscaler'):
        result['upscaler'] = get('upscaler')
    if get('refiner_model'):
        result['refiner'] = get('refiner_model')
        result['refiner_start'] = get('refiner_start')
    if get('tiled_decoding'):
        result['tiled_decoding'] = True
        result['decoding_tile_width'] = v2['decodingTileWidth']
        result['decoding_tile_height'] = v2['decodingTileHeight']
        result['decoding_tile_overlap'] = v2['decodingTileOverlap']
    if get('tiled_diffusion'):
        result['tiled_diffusion'] = True
    return result


def _ct_text_first_edit(conn, lineage, logical, cache=None):
    """Recover a legacy first prompt only when the text-history first edit is
    unambiguous. No speculative replay of later text branches."""
    if logical != 1:
        return None
    if cache is not None and lineage in cache:
        return cache[lineage]
    result = None
    row = conn.execute('SELECT p FROM texthistorynode WHERE __pk0=? ORDER BY __pk1 LIMIT 1', (lineage,)).fetchone()
    if row is not None and row[0] is not None:
        try:
            node = CTFlatTable(row[0])
            vector = node.vector(5, 4)
            if vector is not None and vector[1] > 0:
                at = vector[0]
                if at + 4 <= len(row[0]):
                    first = CTFlatTable(row[0], at + _CT_U32_STRUCT.unpack_from(row[0], at)[0])
                    if first.scalar(0, 'b') == 0:  # positive text
                        range_at = first._offset(1)
                        if range_at is not None and range_at + 8 <= len(row[0]):
                            start, length = _CT_II_STRUCT.unpack_from(row[0], range_at)
                            if start == 0 and length == 0:  # initial insertion
                                result = first.string(2)
        except (CTError, _ct_struct.error, TypeError, ValueError):
            result = None
    if cache is not None:
        cache[lineage] = result
    return result


def _ct_missing_prompt_recovery(conn, record, cache=None):
    if record['text_prompt'] is not None:
        # Native DT's PNG exporter strips spaces at the end of prompt strings.
        # Retain the exact history text separately in the raw FlatBuffer chunk.
        return record['text_prompt'].rstrip(' '), False
    text_lin = record['text_lineage']
    text_edits = record['text_edits']
    if text_lin < 0 or text_edits < 0:
        return '', False
    text = _ct_text_first_edit(conn, text_lin, text_edits, cache=cache)
    if text is not None:
        return text.rstrip(' '), True
    return '', False


def _ct_history_timestamp_us(raw):
    raw = int(raw)
    # Some old history records use seconds rather than microseconds. Reject
    # implausible dates rather than inventing a chronology.
    if 946684800 <= raw < 10_000_000_000:  # 2000 through 2286 as seconds
        return raw * 1_000_000, 'legacy-seconds'
    if 946684800000000 <= raw <= 20_000_000_000_000_000:
        return raw, 'microseconds'
    raise CTError(f'invalid history wall_clock value: {raw}')


def _ct_dt_from_epoch_us(us, utc=False):
    # Integer microseconds are authoritative; floating point must never be
    # used to format the microsecond component.
    whole_seconds, rem_us = divmod(int(us), 1_000_000)
    dt = (_ct_datetime.fromtimestamp(whole_seconds, tz=_ct_timezone.utc) if utc
          else _ct_datetime.fromtimestamp(whole_seconds))
    return dt.replace(microsecond=rem_us)


def _ct_png_chunk(file, kind, content):
    if len(content) > 0x7fffffff:
        raise CTError('PNG chunk exceeds 2 GiB specification limit')
    file.write(_ct_struct.pack('>I', len(content)))
    file.write(kind)
    file.write(content)
    file.write(_ct_struct.pack('>I', _ct_zlib.crc32(content, _ct_zlib.crc32(kind)) & 0xffffffff))


def _ct_png_itxt(keyword, value):
    # Uncompressed international text; valid PNG iTXt structure.
    return keyword.encode('latin-1') + b'\x00\x00\x00\x00\x00' + value.encode('utf-8')


def _ct_xmp(metadata):
    payload = json.dumps(metadata, ensure_ascii=False, separators=(',', ':'), allow_nan=False)
    # XML 1.0 forbids U+FFFE and U+FFFF; escape them as JSON unicode escapes.
    if '\ufffe' in payload:
        payload = payload.replace('\ufffe', '\\ufffe')
    if '\uffff' in payload:
        payload = payload.replace('\uffff', '\\uffff')
    # EXIF UserComment structure compatible with v1.00 source-XMP parser.
    # This is reconstructed database metadata, NOT Draw Things original XMP.
    return ('<?xpacket begin="\ufeff" id="W5M0MpCehiHzreSzNTczkc9d"?>\n'
            '<x:xmpmeta xmlns:x="adobe:ns:meta/">'
            '<rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#">'
            '<rdf:Description xmlns:exif="http://ns.adobe.com/exif/1.0/">'
            '<exif:UserComment>' + _ct_xml_escape.escape(payload) + '</exif:UserComment>'
            '</rdf:Description></rdf:RDF></x:xmpmeta><?xpacket end="w"?>')


_CT_ABS_INT8_LUT = None


def _ct_abs_int8_lut(np):
    global _CT_ABS_INT8_LUT
    if _CT_ABS_INT8_LUT is None:
        _CT_ABS_INT8_LUT = np.array([min(i, 256 - i) for i in range(256)], dtype=np.uint8)
    return _CT_ABS_INT8_LUT


def _ct_filter_scanline(current, previous, bpp, mode, np):
    """Encode one PNG scanline; PNG predictors operate on BYTES, not uint16s."""
    if mode not in ('adaptive', 'none'):
        raise CTError('unsupported PNG scanline filter: ' + str(mode))
    if mode == 'none':
        return b'\x00' + current
    raw = np.frombuffer(current, dtype=np.uint8).reshape(1, -1)
    prev = (np.frombuffer(previous, dtype=np.uint8).reshape(1, -1)
            if previous is not None else None)
    if prev is not None and prev.shape[1] != raw.shape[1]:
        raise CTError('inconsistent PNG scanline width')
    return _ct_filter_band(raw, prev, bpp, 'adaptive', np).tobytes()


def _ct_filter_band(raw, prev_row, bpp, mode, np):
    """Vectorized 2D PNG scanline filter over a (B, row_bytes) uint8 array.

    Produces filter types 0..4 byte-identically to row-by-row adaptive scoring
    while eliminating per-row Python/NumPy dispatch overhead.
    """
    rows, row_bytes = raw.shape
    out = np.empty((rows, row_bytes + 1), dtype=np.uint8)
    if mode == 'none':
        out[:, 0] = 0
        out[:, 1:] = raw
        return out
    lut = _ct_abs_int8_lut(np)
    # Build unfiltered Up reference array.
    if prev_row is None:
        up = np.zeros_like(raw)
        if rows > 1:
            up[1:] = raw[:-1]
    else:
        up = np.empty_like(raw)
        up[0] = prev_row
        if rows > 1:
            up[1:] = raw[:-1]
    # Left and upper-left references shifted by bpp bytes.
    left = np.zeros_like(raw)
    left[:, bpp:] = raw[:, :-bpp]
    upper_left = np.zeros_like(raw)
    upper_left[:, bpp:] = up[:, :-bpp]

    # Score filter 0 (None).
    best_data = raw.copy()
    best_filter = np.zeros(rows, dtype=np.uint8)
    best_score = lut[raw].sum(axis=1, dtype=np.int64)

    # Filter 1 (Sub).
    cand = (raw - left)
    score = lut[cand].sum(axis=1, dtype=np.int64)
    better = score < best_score
    if better.any():
        best_score[better] = score[better]
        best_filter[better] = 1
        best_data[better] = cand[better]

    # Filter 2 (Up).
    cand = (raw - up)
    score = lut[cand].sum(axis=1, dtype=np.int64)
    better = score < best_score
    if better.any():
        best_score[better] = score[better]
        best_filter[better] = 2
        best_data[better] = cand[better]

    # Filter 3 (Average; PNG mandates floor division).
    avg_pred = ((left.astype(np.uint16) + up.astype(np.uint16)) >> 1).astype(np.uint8)
    cand = (raw - avg_pred)
    score = lut[cand].sum(axis=1, dtype=np.int64)
    better = score < best_score
    if better.any():
        best_score[better] = score[better]
        best_filter[better] = 3
        best_data[better] = cand[better]

    # Filter 4 (Paeth: nearest of left, up, upper-left; ties prefer left then up).
    a = left.astype(np.int16)
    b = up.astype(np.int16)
    c = upper_left.astype(np.int16)
    p = a + b - c
    da = np.abs(p - a)
    db = np.abs(p - b)
    dc = np.abs(p - c)
    paeth = np.where((da <= db) & (da <= dc), a,
                     np.where(db <= dc, b, c)).astype(np.uint8)
    cand = (raw - paeth)
    score = lut[cand].sum(axis=1, dtype=np.int64)
    better = score < best_score
    if better.any():
        best_filter[better] = 4
        best_data[better] = cand[better]

    out[:, 0] = best_filter
    out[:, 1:] = best_data
    return out


def _ct_write_rgb_png(path, pixels, json_metadata, workflow, api,
                      original_fb, history_info, bit_depth=16,
                      png_filter="adaptive", compression_level=9, output_fd=None,
                      clip_info=None, *, sync_file=True, assume_finite=False):
    """Write lossless 8- or 16-bit RGB PNG from decoded FPZIP floats.

    Source tensor RGB values are normalized to [-1, 1]. Uses banded 2D NumPy
    quantization and filtering with zero-copy IDAT output. Ownership of
    output_fd always transfers to this function (closed on every exit path).
    """
    np = _ct_np()
    try:
        if bit_depth not in (8, 16):
            raise CTError('unsupported PNG bit depth: ' + str(bit_depth))
        if png_filter not in ('adaptive', 'none'):
            raise CTError('unsupported PNG filter: ' + str(png_filter))
        if isinstance(compression_level, bool) or not isinstance(compression_level, int) or not 0 <= compression_level <= 9:
            raise CTError('PNG compression level must be 0 through 9')
        rgb = np.asarray(pixels, dtype=np.float32)
        if rgb.ndim != 3 or rgb.shape[2] != 3:
            raise CTError('expected an H x W x 3 tensor')
        height, width, _ = rgb.shape
        if not (0 < height <= CT_MAX_DIMENSION and 0 < width <= CT_MAX_DIMENSION):
            raise CTError('unreasonable image dimensions')
        if width * height > CT_SAFE_TOTAL_PIXELS:
            raise CTError('image too large for safe export')
        if not assume_finite and not np.isfinite(rgb).all():
            raise CTError('decoded image contains non-finite pixel values')
        # Transfer output_fd ownership unconditionally into fdopen.
        opener = _ct_os.fdopen(output_fd, 'wb') if output_fd is not None else open(path, 'xb')
        output_fd = None
    except BaseException:
        if output_fd is not None:
            try:
                _ct_os.close(output_fd)
            except OSError:
                pass
        raise
    with opener as out:
        out.write(PNG_SIG)
        _ct_png_chunk(out, b'IHDR', _ct_struct.pack('>IIBBBBB', width, height, bit_depth, 2, 0, 0, 0))
        xmp = _ct_xmp(json_metadata)
        _ct_png_chunk(out, b'iTXt', _ct_png_itxt('XML:com.adobe.xmp', xmp))
        _ct_png_chunk(out, b'tEXt', b'workflow\0' + json_text(workflow).encode('ascii'))
        _ct_png_chunk(out, b'tEXt', b'prompt\0' + json_text(api).encode('ascii'))
        _ct_png_chunk(out, b'iTXt', _ct_png_itxt('ComfyThings:provenance', json.dumps(history_info, ensure_ascii=True, separators=(',', ':'))))
        _ct_png_chunk(out, b'iTXt', _ct_png_itxt('ComfyThings:history_flatbuffers_b64', _ct_base64.b64encode(original_fb).decode('ascii')))
        if clip_info is not None:
            _ct_png_chunk(out, b'iTXt', _ct_png_itxt('ComfyThings:clip_flatbuffers_b64',
                          _ct_base64.b64encode(clip_info['raw']).decode('ascii')))
        strategy = _ct_zlib.Z_FILTERED if png_filter == 'adaptive' else _ct_zlib.Z_DEFAULT_STRATEGY
        compressor = _ct_zlib.compressobj(level=compression_level, method=_ct_zlib.DEFLATED,
                                          wbits=_ct_zlib.MAX_WBITS, memLevel=9, strategy=strategy)
        pending = bytearray()
        prev_row = None
        bpp = (bit_depth // 8) * 3
        band_rows = 32 if bit_depth == 16 else 64
        max_val = 255.0 if bit_depth == 8 else 65535.0
        target_dtype = np.uint8 if bit_depth == 8 else np.dtype('>u2')

        def push(data):
            if not data:
                return
            pending.extend(data)
            if len(pending) >= 1024 * 1024:
                view = memoryview(pending)
                offset = 0
                limit = len(pending)
                while limit - offset >= 1024 * 1024:
                    _ct_png_chunk(out, b'IDAT', view[offset:offset + 1024 * 1024])
                    offset += 1024 * 1024
                view.release()
                if offset:
                    del pending[:offset]

        for y0 in range(0, height, band_rows):
            band = rgb[y0:min(y0 + band_rows, height)]
            # Preserve float64 intermediate so quantization is bit-exact and unbiased.
            scaled = (np.clip(band, -1.0, 1.0).astype(np.float64) * 0.5 + 0.5)
            packed = np.rint(scaled * max_val).astype(target_dtype, copy=False)
            raw = np.ascontiguousarray(packed).view(np.uint8).reshape(band.shape[0], width * bpp)
            encoded_band = _ct_filter_band(raw, prev_row, bpp, png_filter, np)
            push(compressor.compress(memoryview(encoded_band)))
            prev_row = raw[-1].copy()
        push(compressor.flush())
        if pending:
            _ct_png_chunk(out, b'IDAT', memoryview(pending))
        _ct_png_chunk(out, b'IEND', b'')
        out.flush()
        if sync_file:
            _ct_os.fsync(out.fileno())


def _ct_provenance_in_file(path):
    """Read early provenance, even when later PNG data is truncated (recovery path)."""
    prefix = b'ComfyThings:provenance\x00'
    try:
        with path.open('rb') as file:
            if file.read(8) != PNG_SIG:
                return None
            for _ in range(80):
                header = file.read(8)
                if len(header) != 8:
                    return None
                count, kind = _ct_struct.unpack('>I4s', header)
                if kind in (b'IDAT', b'IEND') or count > 16 * 1024 * 1024:
                    return None
                if kind != b'iTXt' or count < len(prefix):
                    file.seek(count + 4, 1)
                    continue
                head = file.read(len(prefix))
                if len(head) != len(prefix):
                    return None
                if head != prefix:
                    file.seek(count - len(prefix) + 4, 1)
                    continue
                rest = file.read(count - len(prefix))
                crc = file.read(4)
                if len(rest) != count - len(prefix) or len(crc) != 4:
                    return None
                payload = head + rest
                if _ct_struct.unpack('>I', crc)[0] != _ct_zlib.crc32(payload, _ct_zlib.crc32(kind)) & 0xffffffff:
                    return None
                keyword, value = _text_value(kind, payload)
                if keyword == 'ComfyThings:provenance' and value:
                    parsed = json.loads(value)
                    return parsed if isinstance(parsed, dict) else None
    except (OSError, ValueError, _ct_struct.error, ConversionError):
        pass
    return None


def _ct_record_key_matches(meta, record_key):
    if not isinstance(meta, dict) or not record_key:
        return False
    return all(k in meta and type(meta[k]) is type(v) and meta[k] == v for k, v in record_key.items())


def _ct_choose_path(dest, stem, record_key, claimed, foreign_cache=None):
    """Find this record's original filename, never commandeering unknown files."""
    for idx in range(1_000_000):
        name = stem + ('' if idx == 0 else '_' + str(idx)) + '.png'
        candidate = dest / name
        if candidate in claimed:
            continue
        if candidate.is_symlink():
            continue
        if not candidate.exists():
            claimed.add(candidate)
            return candidate, False
        if foreign_cache is not None and candidate in foreign_cache:
            meta = foreign_cache[candidate]
        else:
            meta = _ct_provenance_in_file(candidate)
            if foreign_cache is not None:
                foreign_cache[candidate] = meta
        if _ct_record_key_matches(meta, record_key):
            claimed.add(candidate)
            return candidate, True
    raise CTError('excessive filename collisions for ' + stem)


def _ct_verify_idat_stream(path, width, height, bit_depth):
    """Stream-validate compressed pixels: zlib EOF, row sizes, filter bytes.

    scan_png validates CRCs first. This additionally detects a PNG with valid
    chunk CRCs/IEND but a truncated or malformed compressed pixel stream.
    It doesn't materialize all decoded pixels in memory.
    """
    stride = width * 3 * (bit_depth // 8) + 1
    remaining_row = stride
    rows = 0
    inflater = _ct_zlib.decompressobj()
    ended = False
    seen_idat = False
    idat_closed = False
    inflate_window = max(256 * 1024, stride * 64)

    def consume(decoded):
        nonlocal remaining_row, rows
        offset = 0
        dlen = len(decoded)
        while offset < dlen:
            if rows >= height:
                raise CTError('PNG decompressed pixel stream exceeds expected dimensions')
            if remaining_row == stride:
                full_rows = (dlen - offset) // stride
                if full_rows > 1:
                    if rows + full_rows > height:
                        raise CTError('PNG decompressed pixel stream exceeds expected dimensions')
                    if max(decoded[offset:offset + full_rows * stride:stride]) > 4:
                        raise CTError('invalid PNG scanline filter type')
                    rows += full_rows
                    offset += full_rows * stride
                    continue
                if decoded[offset] > 4:
                    raise CTError('invalid PNG scanline filter type')
            take = min(remaining_row, dlen - offset)
            remaining_row -= take
            offset += take
            if remaining_row == 0:
                rows += 1
                remaining_row = stride

    with path.open('rb') as stream:
        if stream.read(8) != PNG_SIG:
            raise CTError('invalid PNG signature')
        while True:
            head = stream.read(8)
            if len(head) != 8:
                raise CTError('PNG chunk missing or truncated')
            count, kind = _ct_struct.unpack('>I4s', head)
            if kind == b'IDAT':
                if idat_closed:
                    raise CTError('non-consecutive PNG IDAT chunks')
                seen_idat = True
                while count:
                    part = stream.read(min(count, 256 * 1024))
                    if not part:
                        raise CTError('truncated PNG IDAT')
                    count -= len(part)
                    if ended:
                        raise CTError('trailing data after PNG zlib stream')
                    while part:
                        try:
                            decoded = inflater.decompress(part, inflate_window)
                        except _ct_zlib.error as exc:
                            raise CTError('corrupt PNG zlib stream: ' + str(exc)) from exc
                        consume(decoded)
                        part = inflater.unconsumed_tail
                        if inflater.eof:
                            if inflater.unused_data or part:
                                raise CTError('trailing data after PNG zlib stream')
                            ended = True
                            break
            else:
                if seen_idat:
                    idat_closed = True
                stream.seek(count, 1)
            if len(stream.read(4)) != 4:
                raise CTError('truncated PNG CRC')
            if kind == b'IEND':
                break
    if not ended or rows != height or remaining_row != stride:
        raise CTError('incomplete PNG image data or invalid zlib stream')


def _ct_validate_export(path, expected, dims, depth, metadata, workflow, api,
                        *, deep_pixels=True, clip_info=None, history_blob=None,
                        scan=None):
    """Validate published/staged output before treating it as complete."""
    if scan is None:
        scan = scan_png(path)  # all PNG chunk CRCs, final IEND, dimensions
    if scan['dims'] != dims:
        raise CTError('saved PNG dimensions mismatch')
    ihdr = scan.get('ihdr')
    if ihdr is None:
        with path.open('rb') as file:
            file.seek(24)
            ihdr = tuple(file.read(5))
    if ihdr != (depth, 2, 0, 0, 0):
        raise CTError(f'PNG is not non-interlaced {depth}-bit RGB')
    prov = scan['texts'].get('ComfyThings:provenance') or []
    if len(prov) != 1:
        raise CTError('missing or repeated ComfyThings provenance')
    stored = json.loads(prov[0])
    if not isinstance(stored, dict) or stored != expected:
        raise CTError('ComfyThings provenance differs from this export request')
    if len(scan['xmp']) != 1 or drawthings_json(scan) != metadata:
        raise CTError('reconstructed Draw Things metadata mismatch')
    if len(scan['texts'].get('workflow', [])) != 1 or len(scan['texts'].get('prompt', [])) != 1:
        raise CTError('missing or repeated ComfyUI workflow/prompt')
    if json.loads(scan['texts']['workflow'][0]) != workflow or json.loads(scan['texts']['prompt'][0]) != api:
        raise CTError('ComfyUI workflow/prompt mismatch')
    raw_hist = scan['texts'].get('ComfyThings:history_flatbuffers_b64') or []
    if len(raw_hist) != 1:
        raise CTError('missing or repeated source history record')
    if history_blob is not None and raw_hist[0] != _ct_base64.b64encode(history_blob).decode('ascii'):
        raise CTError('source history record mismatch')
    if clip_info is not None:
        raw = scan['texts'].get('ComfyThings:clip_flatbuffers_b64') or []
        if len(raw) != 1 or raw[0] != _ct_base64.b64encode(clip_info['raw']).decode('ascii'):
            raise CTError('missing/mismatched original video clip FlatBuffers record')
    if deep_pixels:
        _ct_verify_idat_stream(path, *dims, depth)
    return scan


def _ct_is_workflow_metadata_refresh(path, previous, expected, dims, depth,
                                     metadata, clip_info, history_blob, scan=None):
    """Distinguish an intact, out-of-date CT workflow from a damaged PNG."""
    try:
        if (not isinstance(previous, dict) or previous == expected or
                (previous.get('workflow_fingerprint') == expected.get('workflow_fingerprint') and
                 previous.get('workflow_policy') == expected.get('workflow_policy'))):
            return False
        if scan is None:
            scan = scan_png(path)  # checks PNG CRC, dimensions and IEND
        if scan['dims'] != dims:
            return False
        ihdr = scan.get('ihdr')
        if ihdr is None:
            with path.open('rb') as stream:
                stream.seek(24)
                ihdr = tuple(stream.read(5))
        if ihdr != (depth, 2, 0, 0, 0):
            return False
        if len(scan['xmp']) != 1 or drawthings_json(scan) != metadata:
            return False
        prov = scan['texts'].get('ComfyThings:provenance') or []
        if len(prov) != 1 or json.loads(prov[0]) != previous:
            return False
        raw_history = scan['texts'].get('ComfyThings:history_flatbuffers_b64') or []
        if raw_history != [_ct_base64.b64encode(history_blob).decode('ascii')]:
            return False
        if clip_info is not None:
            raw_clip = scan['texts'].get('ComfyThings:clip_flatbuffers_b64') or []
            if raw_clip != [_ct_base64.b64encode(clip_info['raw']).decode('ascii')]:
                return False
        graphs = scan['texts'].get('workflow') or []
        prompts = scan['texts'].get('prompt') or []
        if len(graphs) != 1 or len(prompts) != 1:
            return False
        old_workflow = json.loads(graphs[0])
        old_api = json.loads(prompts[0])
        validate_graph(old_workflow, old_api)
        fingerprint = hashlib.sha256((json_text(old_workflow) + '\0' +
                                      json_text(old_api)).encode('utf-8')).hexdigest()
        if fingerprint != previous.get('workflow_fingerprint'):
            return False
        _ct_verify_idat_stream(path, *dims, depth)
        return True
    except (OSError, ValueError, TypeError, KeyError, IndexError, CTError, ConversionError, _ct_zlib.error):
        return False


def _ct_check_settings(old, new):
    keys = ('ckpt_to_safetensors', 'filename_timezone', 'image_encoding',
            'png_filter', 'png_compression_level')
    differences = [f'{key}: existing={old.get(key)!r}, requested={new.get(key)!r}'
                   for key in keys if old.get(key) != new.get(key)]
    upgrading_video_graph = (old.get('clip_id') == new.get('clip_id') and
        old.get('frame_index') == 0 and new.get('frame_index') == 0 and
        old.get('content_type') in ('video_frame', 'video_workflow') and
        new.get('content_type') in ('video_frame', 'video_workflow'))
    old_mode = old.get('workflow_policy', 'unspecified')
    new_mode = new.get('workflow_policy', 'unspecified')
    if old_mode != new_mode and not upgrading_video_graph:
        differences.append('workflow policy: existing=%r, requested=%r' % (old_mode, new_mode))
    if (old.get('workflow_fingerprint') or new.get('workflow_fingerprint')) and (
            old.get('workflow_fingerprint') != new.get('workflow_fingerprint')) and not upgrading_video_graph:
        differences.append('workflow definition changed (catalog/graph may differ)')
    if differences:
        raise CTError('existing export has different settings (' +
                      '; '.join(differences) +
                      '). Resume with the original settings or use another output directory.')


_CT_CIVITAI_DERIVED_KEYS = frozenset({
    'workflow_fingerprint', 'workflow_status', 'workflow_family',
    'model_identification', 'model_family_source', 'model_family_label',
    'video_workflow_status',
})


def _ct_resume_previous_civitai_export(candidate, previous, requested, dims,
                                      bit_depth, metadata, clip_info=None,
                                      history_blob=None):
    """Reuse a fully verified existing PNG when live Civitai identification
    is unavailable and all non-Civitai provenance fields match."""
    if (previous.get('model_identification') != 'confirmed' or
            previous.get('model_family_source') != 'Civitai' or
            not previous.get('workflow_fingerprint')):
        return False
    try:
        for key in set(requested) | set(previous):
            if key in _CT_CIVITAI_DERIVED_KEYS:
                continue
            if previous.get(key) != requested.get(key):
                return False
        identical_settings = dict(requested)
        identical_settings['workflow_fingerprint'] = previous['workflow_fingerprint']
        _ct_check_settings(previous, identical_settings)
        scan = scan_png(candidate)
        texts = scan.get('texts') or {}
        workflow_texts = texts.get('workflow') or []
        api_texts = texts.get('prompt') or []
        if len(workflow_texts) != 1 or len(api_texts) != 1:
            return False
        workflow = json.loads(workflow_texts[0])
        api = json.loads(api_texts[0])
        expected_hash = hashlib.sha256((json_text(workflow) + '\0' + json_text(api)).encode('utf-8')).hexdigest()
        if expected_hash != previous['workflow_fingerprint']:
            return False
        validate_graph(workflow, api)
        _ct_validate_export(candidate, previous, dims, bit_depth, metadata,
                            workflow, api, deep_pixels=True, clip_info=clip_info,
                            history_blob=history_blob, scan=scan)
        return True
    except (OSError, ValueError, TypeError, KeyError, IndexError, CTError, ConversionError, _ct_zlib.error):
        return False


def _ct_output_lock(dest):
    """Hold a nonblocking output lock during export without unlink races."""
    @_ct_contextmanager
    def locked():
        path = dest / '.comfythings.lock'
        flags = _ct_os.O_CREAT | _ct_os.O_RDWR | getattr(_ct_os, 'O_NOFOLLOW', 0)
        try:
            raw_fd = _ct_os.open(str(path), flags, 0o600)
        except OSError as exc:
            raise CTError('cannot open output lock file %s: %s' % (path, exc)) from exc
        with _ct_os.fdopen(raw_fd, 'r+b') as lock:
            try:
                if _ct_os.name == 'nt':
                    import msvcrt
                    lock.seek(0)
                    msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
                else:
                    import fcntl
                    fcntl.flock(lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            except (OSError, BlockingIOError) as exc:
                raise CTError('another ComfyThings export is using this output directory: ' + str(dest)) from exc
            try:
                yield
            finally:
                try:
                    if _ct_os.name == 'nt':
                        lock.seek(0)
                        msvcrt.locking(lock.fileno(), msvcrt.LK_UNLCK, 1)
                    else:
                        fcntl.flock(lock.fileno(), fcntl.LOCK_UN)
                except OSError:
                    pass
    return locked()


def _ct_cleanup_abandoned_staging(dest):
    """Remove abandoned staging files in root and immediate clip subdirectories."""
    removed = 0
    dirs = [dest]
    videos_dir = dest / 'videos'
    if videos_dir.is_dir() and not videos_dir.is_symlink():
        dirs.append(videos_dir)
        try:
            for entry in videos_dir.iterdir():
                if entry.is_dir() and not entry.is_symlink():
                    dirs.append(entry)
        except OSError:
            pass
    for d in dirs:
        for path in d.glob('.comfythings-*.ctpart'):
            try:
                if path.is_file() and not path.is_symlink():
                    path.unlink()
                    removed += 1
            except OSError as exc:
                print('    WARNING: could not clear abandoned staging file %s: %s'
                      % (path.name, exc), file=_ct_sys.stderr)
    return removed


def _ct_sync_dir(directory):
    if _ct_os.name == 'nt':
        return
    try:
        fd = _ct_os.open(str(directory), _ct_os.O_RDONLY)
        try:
            _ct_os.fsync(fd)
        finally:
            _ct_os.close(fd)
    except OSError:
        pass


_CT_HARDLINK_UNSUPPORTED_ERRNOS = frozenset(
    e for e in (getattr(_ct_errno, 'ENOTSUP', None),
                getattr(_ct_errno, 'EOPNOTSUPP', None),
                getattr(_ct_errno, 'EPERM', None),
                getattr(_ct_errno, 'EXDEV', None))
    if e is not None
)


def _ct_link_or_copy_exclusive(src, dst):
    """Create dst exclusively without overwriting; fall back on exFAT/FAT32/SMB."""
    if dst.is_symlink() or dst.exists():
        raise FileExistsError(str(dst))
    try:
        _ct_os.link(src, dst)
        return 'linked'
    except OSError as exc:
        if exc.errno not in _CT_HARDLINK_UNSUPPORTED_ERRNOS:
            raise
    # Fallback for filesystems without hard links (caller holds output lock).
    tmp = dst.parent / ('.comfythings-cp-' + str(_ct_os.getpid()) + '-' + dst.name + '.ctpart')
    try:
        _ct_shutil.copy2(src, tmp)
        if dst.is_symlink() or dst.exists():
            raise FileExistsError(str(dst))
        _ct_os.replace(tmp, dst)
        return 'copied'
    except BaseException:
        try:
            tmp.unlink(missing_ok=True)
        except OSError:
            pass
        raise


def _ct_publish_temp(temp_path, destination, repair=False, *, sync_dirs=None):
    """Publish fully verified bytes atomically. Never overwrite a new export.

    Hard-link publication is atomic and fails if another file owns the name;
    on exFAT/FAT32/SMB volumes lacking hard links, falls back safely under the
    exporter output lock.
    """
    if repair:
        if not destination.exists() or destination.is_symlink():
            raise CTError('damaged export disappeared before repair; refusing replacement')
        _ct_os.replace(temp_path, destination)
    else:
        if destination.is_symlink():
            raise CTError('refusing to overwrite symlink: ' + str(destination))
        try:
            _ct_os.link(temp_path, destination)  # exclusive, never overwrites
            temp_path.unlink()
        except FileExistsError as exc:
            raise CTError('destination already exists: ' + str(destination)) from exc
        except OSError as exc:
            if exc.errno not in _CT_HARDLINK_UNSUPPORTED_ERRNOS:
                raise
            if destination.is_symlink() or destination.exists():
                raise CTError('destination already exists: ' + str(destination)) from exc
            _ct_os.replace(temp_path, destination)
    if sync_dirs is not None:
        sync_dirs.add(destination.parent)
        if temp_path.parent != destination.parent:
            sync_dirs.add(temp_path.parent)
    else:
        _ct_sync_dir(destination.parent)
        if temp_path.parent != destination.parent:
            _ct_sync_dir(temp_path.parent)


_CT_LIGHT_HISTORY_FIELDS = (
    'wall_clock', 'clip_id', 'index_in_a_clip', 'seed', 'model',
    'start_width', 'start_height', 'tensor_id', 'generated', 'reason',
)


def _ct_collect_history(conn, progress=None):
    """Isolate broken history entries so other generations can still export.

    Extracts only lightweight fields needed for sorting/preflight; full 115-field
    dictionaries are parsed lazily on export to cut RAM usage sharply on large DBs.
    """
    results, errors = [], []
    scanned = 0
    for lineage, logical, blob in conn.execute(
            'SELECT __pk0,__pk1,p FROM tensorhistorynode'):
        scanned += 1
        if progress is not None and scanned % 256 == 0:
            progress.update(scanned)
        try:
            tbl = CTFlatTable(blob)
            if not tbl.get('generated', _CT_HISTORY_COMPILED) or tbl.get('reason', _CT_HISTORY_COMPILED) not in (0, 1):
                continue
            model = tbl.get('model', _CT_HISTORY_COMPILED)
            if not model:
                raise CTError('generated-image entry has invalid model or seed')
            wall_clock = tbl.get('wall_clock', _CT_HISTORY_COMPILED)
            unix_us, ts_kind = _ct_history_timestamp_us(wall_clock)
            light = {name: tbl.get(name, _CT_HISTORY_COMPILED) for name in _CT_LIGHT_HISTORY_FIELDS}
            results.append((unix_us, lineage, logical, ts_kind, blob, light))
        except Exception as exc:
            errors.append((lineage, logical, str(exc)))
    if progress is not None:
        progress.update(scanned)
    results.sort(key=lambda r: (r[0], r[1], r[2]))
    return results, errors


def _ct_read_clips(conn, progress=None):
    """Decode clip.fbs records from Draw Things' clip table, never infer FPS.

    Frame history fps_id is not actual playback FPS; the clip table is.
    The complete raw clip FlatBuffer is also preserved in every frame PNG.
    """
    present = {r[0] for r in conn.execute("SELECT name FROM sqlite_master WHERE type='table'")}
    if 'clip' not in present:
        return {}
    found = {}
    scanned = 0
    for key, raw in conn.execute('SELECT __pk0,p FROM clip ORDER BY __pk0'):
        scanned += 1
        if progress is not None and scanned % 32 == 0:
            progress.update(scanned)
        if key in found:
            raise CTError('duplicate Draw Things clip ID: %s' % key)
        try:
            table = CTFlatTable(raw)
            clip_id = table.scalar(0, 'q', 0)
            count = table.scalar(1, 'i', 0)
            fps = table.scalar(2, 'd', 0.0)
            width = table.scalar(3, 'i', 0)
            height = table.scalar(4, 'i', 0)
            audio_id = table.scalar(5, 'q', 0)
        except (CTError, TypeError, ValueError, _ct_struct.error) as exc:
            raise CTError('corrupt Draw Things clip record for clip ID %s: %s' % (key, exc)) from exc
        if (clip_id != key or clip_id < 0 or not 0 < count <= 1_000_000 or
                not _ct_math.isfinite(fps) or not 0 < fps < 10_000 or
                not 0 < width <= CT_MAX_DIMENSION or
                not 0 < height <= CT_MAX_DIMENSION or
                width * height > CT_SAFE_TOTAL_PIXELS):
            raise CTError('invalid Draw Things clip record for clip ID %s' % key)
        found[key] = {'id': key, 'count': count, 'fps': fps,
                      'width': width, 'height': height, 'audio_id': audio_id,
                      'raw': raw}
    if progress is not None:
        progress.update(scanned)
    return found


def _ct_preflight_video(records, clips):
    """Validate clip membership; collect frame ordering without SQLite assumptions."""
    groups = {}
    for row in records:
        raw_id = row[5].get('clip_id', -1)
        if raw_id == -1:
            continue
        if type(raw_id) is not int or raw_id < 0 or raw_id not in clips:
            raise CTError('generated frame references invalid/missing clip ID %r' % raw_id)
        index = row[5].get('index_in_a_clip')
        if type(index) is not int or not 0 <= index < clips[raw_id]['count']:
            raise CTError('clip %s has invalid frame index %r' % (raw_id, index))
        groups.setdefault(raw_id, []).append(row)
    warnings = []
    for cid, rows in groups.items():
        seen = set()
        for row in rows:
            idx = row[5]['index_in_a_clip']
            if idx in seen:
                raise CTError('clip %s contains duplicate frame index %s' % (cid, idx))
            seen.add(idx)
        if len(seen) != clips[cid]['count']:
            missing = list(_ct_itertools.islice(
                (i for i in range(clips[cid]['count']) if i not in seen), 13))
            warnings.append('clip %s: %s of %s frames present, missing zero-based indices: %s'
                            % (cid, len(seen), clips[cid]['count'],
                               ', '.join(map(str, missing[:12])) +
                               (' ...' if len(missing) > 12 else '')))
        rows.sort(key=lambda row: row[5]['index_in_a_clip'])
        # A generation's num_frames setting does not have to equal the number
        # of frames persisted in its parent clip. Report it once per clip,
        # not once per frame (which can spam thousands of warnings).
        differing = {}
        for row in rows:
            gen_count = row[5].get('num_frames')
            if type(gen_count) is int and gen_count != clips[cid]['count']:
                differing[gen_count] = differing.get(gen_count, 0) + 1
        if differing:
            setting_summary = ', '.join('%s (%s frame histories)' % (n, count)
                                        for n, count in sorted(differing.items()))
            warnings.append('clip %s: stored clip length=%s; historical generation numFrames=%s; '
                            'using stored clip count and original frame indexes for export'
                            % (cid, clips[cid]['count'], setting_summary))
    # A clip can have a database record even when no generated frames survive.
    for cid in sorted(set(clips) - set(groups)):
        warnings.append('clip %s has no eligible generated frames' % cid)
    return groups, warnings


def _ct_is_ltx23(meta, resolution):
    spec=(resolution or {}).get('spec') or {}
    return spec.get('version') == 'ltx2_3' and (resolution or {}).get('status') == 'confirmed'


def _ct_ltx_family_workflow(config, *, family, task):
    """Reusable LTX audiovisual diffusion graph for LTX family revisions.

    Uses node names and ports from Comfy-Org's *official* LTX-2.3 T2V
    blueprint. Original DT .ckpt asset strings and official DT text encoder
    filenames remain unchanged; no Comfy-formatted weights are fabricated.
    Unlike the official 2-stage blueprint this is a one-pass, editable
    baseline pending in-app ComfyUI validation and original I2V source media.
    """
    meta,clip,resolution = (config[key] for key in ('meta','clip','resolution'))
    spec=resolution.get('spec') or {}
    original_model=config['model']
    is_ltx23=(family == 'LTX-2.3')
    # One architecture template covers the official full and distilled models;
    # the loader selection is configuration, not a separate generation routine.
    if is_ltx23:
        model=original_model
    elif 'distilled' in original_model.casefold():
        model='ltx-2-19b-distilled.safetensors'
    else:
        model='ltx-2-19b-dev.safetensors'
    encoder=(spec.get('text_encoder') if is_ltx23 else
             'gemma_3_12B_it_fp4_mixed.safetensors')
    g=VideoGraph()
    warnings = [
        family + ' editable single-pass native-node baseline; original generation may have used additional stages.',
        'Select the installed model and text encoder in the loader nodes.',
        'The original generation settings are recorded; the ComfyUI sampler and schedule may not match exactly.',
    ]
    if not is_ltx23:
        warnings.append('LTX-2 native single-pass reference adapted to the recorded video settings.')
        if task == 't2v' and not _ct_explicit_video_task(meta):
            warnings.append('Source T2V/I2V task not confirmed; text-to-video baseline selected. No input image is fabricated.')
    elif _ct_explicit_video_task(meta) == 'i2v' and task == 't2v':
        warnings.append('Source task is explicitly I2V, but only the LTX-2.3 T2V baseline is registered; verify input conditioning in ComfyUI.')
    elif not _ct_explicit_video_task(meta):
        warnings.append('T2V versus I2V source task unconfirmed; no output frame is used as an input.')
    if task == 'i2v':
        warnings.append('Select the original source image in LoadImage before execution.')
    if not encoder:
        # No text encoder name available; never fabricate one. Keep source
        # provenance and an honest informational-only workflow instead.
        w,a,n=_ct_video_workflow(meta,clip,0,resolution=None,reconstruct=False)
        return w,a,n+warnings+['No text encoder filename from official DT catalog.']
    try:
        sampler, schedule = sampler_mapping(str(meta.get('sampler') or ''), warnings)
    except (ValueError, ConversionError):
        sampler, schedule = 'euler', 'normal'
        warnings.append('Sampler has no confirmed ComfyUI counterpart; provisional Euler/normal used.')
    body='\n'.join([
        'ORIGINAL DRAW THINGS VIDEO — '+family,
        'Model: '+original_model,
        'Family: '+family+' (official exact-filename catalog)',
        'DT text encoder: '+str(encoder),
        'Seed: '+str(meta.get('seed')),
        'Steps: '+str(meta.get('steps')),
        'Original sampler: '+str(meta.get('sampler')),
        'Guidance: '+str(meta.get('scale')),
        'Stored frames: '+str(clip['count']),
        'Recorded generation numFrames: '+str(meta.get('numFrames','not recorded')),
        'FPS from clip: '+str(clip['fps']),
        'Dimensions: %s x %s' % (clip['width'],clip['height']),
        '', 'WORKFLOW LIMITATIONS', *warnings,
        '', 'Source FlatBuffers are retained in the optional first-frame workflow PNG, not the video container.',
    ])
    g.note(family+' VIDEO — SOURCE & LIMITATIONS',body,[-1320,0])
    g.note('ORIGINAL NEGATIVE PROMPT',str(meta.get('uc') or '(empty)'),[-1320,740])
    # Official native ComfyUI loader names; original DT names unchanged.
    ckpt=g.add('CheckpointLoaderSimple','Video diffusion checkpoint',[0,0],
               [], [('MODEL','MODEL'),('CLIP','CLIP'),('VAE','VAE')],{'ckpt_name':model})
    text=g.add('LTXAVTextEncoderLoader',family+' text encoder',[0,320],[],
               [('CLIP','CLIP')],{'text_encoder':encoder,'ckpt_name':model,'device':'default'})
    positive,negative=g.prompt_pair(text,config['positive'],config['negative'],
                                    [450,80],[450,400])
    conditioned=g.add('LTXVConditioning','Recorded clip frame rate',[890,200],
              [('positive','CONDITIONING'),('negative','CONDITIONING')],
              [('positive','CONDITIONING'),('negative','CONDITIONING')],{'frame_rate':float(clip['fps'])})
    g.connect(positive,'CONDITIONING',conditioned,'positive')
    g.connect(negative,'CONDITIONING',conditioned,'negative')
    video=g.add('EmptyLTXVLatentVideo','Original video dimensions',[890,580],[],
                [('LATENT','LATENT')],{'width':clip['width'],'height':clip['height'],
                                      'length':clip['count'],'batch_size':1})
    # The I2V task has a distinct latent-injection topology. No source image
    # is selected unless it is provided explicitly by the user in ComfyUI.
    if task=='i2v':
        input_image=g.add('LoadImage','Choose original I2V input',[0,920],[],
                          [('IMAGE','IMAGE'),('MASK','MASK')],
                          {'image':''},widgets=['','image'])
        scaled=g.add('ImageScale','Resize conditioning image',[420,1070],
                     [('image','IMAGE')],[('IMAGE','IMAGE')],
                     {'upscale_method':'lanczos','width':config['width'],
                      'height':config['height'],'crop':'center'})
        g.connect(input_image,'IMAGE',scaled,'image')
        pre=g.add('LTXVPreprocess','Prepare conditioning image',[850,1180],
                  [('image','IMAGE')],[('output_image','IMAGE')],
                  {'img_compression':33})
        g.connect(scaled,'IMAGE',pre,'image')
        image_latent=g.add('LTXVImgToVideoInplace','Condition video latents',[1130,990],
                           [('vae','VAE'),('image','IMAGE'),('latent','LATENT')],
                           [('latent','LATENT')],{'strength':1.0,'bypass':False})
        g.connect(ckpt,'VAE',image_latent,'vae')
        g.connect(pre,'output_image',image_latent,'image')
        g.connect(video,'LATENT',image_latent,'latent')
        video=image_latent
    audio_vae=g.add('LTXVAudioVAELoader','LTX audio VAE',[0,590],[],
                    [('Audio VAE','VAE')],{'ckpt_name':model})
    audio_lat=g.add('LTXVEmptyLatentAudio','LTX audio latent',[890,910],
                    [('audio_vae','VAE')],[('LATENT','LATENT')],
                    {'frames_number':clip['count'],'frame_rate':float(clip['fps']), 'batch_size':1})
    g.connect(audio_vae,'Audio VAE',audio_lat,'audio_vae')
    join=g.add('LTXVConcatAVLatent','Join video and audio latents',[1350,600],
               [('video_latent','LATENT'),('audio_latent','LATENT')],[('latent','LATENT')],{})
    g.connect(video,'latent' if task=='i2v' else 'LATENT',join,'video_latent')
    g.connect(audio_lat,'LATENT',join,'audio_latent')
    seed=config['seed']
    steps=config['steps']
    cfg=config['guidance']
    noise=g.add('RandomNoise','Recorded seed',[1350,40],[],[('NOISE','NOISE')],
                {'noise_seed':seed},widgets=[seed,'fixed'])
    sampler_node=g.add('KSamplerSelect','Best-effort sampling method',[1350,260],[],
                       [('SAMPLER','SAMPLER')],{'sampler_name':sampler})
    guider=g.add('CFGGuider','Recovered guidance',[1850,0],
          [('model','MODEL'),('positive','CONDITIONING'),('negative','CONDITIONING')],
          [('GUIDER','GUIDER')],{'cfg':cfg})
    g.connect(ckpt,'MODEL',guider,'model')
    g.connect(conditioned,'positive',guider,'positive');g.connect(conditioned,'negative',guider,'negative')
    sigma=g.add('BasicScheduler','Provisional diffusion schedule',[1850,330],
                [('model','MODEL')],[('SIGMAS','SIGMAS')],
                {'scheduler':schedule,'steps':steps,'denoise':1.0})
    g.connect(ckpt,'MODEL',sigma,'model')
    samples=g.add('SamplerCustomAdvanced',family+' single-pass sampler',[2320,200],
          [('noise','NOISE'),('guider','GUIDER'),('sampler','SAMPLER'),('sigmas','SIGMAS'),('latent_image','LATENT')],
          [('output','LATENT'),('denoised_output','LATENT')],{})
    for n,sn,dn in ((noise,'NOISE','noise'),(guider,'GUIDER','guider'),
                    (sampler_node,'SAMPLER','sampler'),(sigma,'SIGMAS','sigmas'),
                    (join,'latent','latent_image')):
        g.connect(n,sn,samples,dn)
    split=g.add('LTXVSeparateAVLatent','Separate generated A/V',[2790,200],
                [('av_latent','LATENT')],[('video_latent','LATENT'),('audio_latent','LATENT')],{})
    g.connect(samples,'output',split,'av_latent')
    dec=g.add('VAEDecode','Decode video frames',[3220,100],
             [('samples','LATENT'),('vae','VAE')],[('IMAGE','IMAGE')],{})
    g.connect(split,'video_latent',dec,'samples');g.connect(ckpt,'VAE',dec,'vae')
    aud=g.add('LTXVAudioVAEDecode','Decode synchronized audio',[3220,440],
             [('samples','LATENT'),('audio_vae','VAE')],[('Audio','AUDIO')],{})
    g.connect(split,'audio_latent',aud,'samples');g.connect(audio_vae,'Audio VAE',aud,'audio_vae')
    g.video_output(dec,float(clip['fps']),[3670,150],[4100,150],
                   audio_id=aud,save_format='mp4')
    w,a=g.finish()
    return w,a,warnings




def _ct_is_ltx2(meta, resolution):
    """Use official architecture classification; distinguish LTX-2 from 2.3."""
    spec=(resolution or {}).get('spec') or {}
    return (resolution or {}).get('status')=='confirmed' and \
           _ct_version_identity(spec.get('version',''))=='ltx2'


def _ct_ltx2_generation_task(meta):
    task=_ct_explicit_video_task(meta)
    if task:
        return task
    model=str(meta.get('model') or '').casefold()
    # Only explicit checkpoint task suffixes distinguish I2V/T2V here.
    if re.search(r'(?:^|[_-])i2v(?:[_-]|\.)',model):
        return 'i2v'
    return 't2v'


def _ct_is_wan21_i2v(meta, resolution):
    """Identify official Wan 2.1 14B I2V by exact model and family.

    Some later Wan model specifications have historically shared family tags.
    Never infer an I2V architecture from the family tag alone.
    """
    model=str(meta.get('model') or '').replace('\\','/').rsplit('/',1)[-1].casefold()
    spec=(resolution or {}).get('spec') or {}
    return (resolution or {}).get('status') == 'confirmed' and (
        spec.get('version') in ('wan21_14b','wan_v2_1_14b') and
        model.startswith(('wan_v2.1_14b_i2v_','wan_2.1_14b_i2v_')))


def _ct_wan21_i2v_workflow(meta, clip, resolution):
    """Construct an editable native ComfyUI Wan 2.1 14B I2V workflow.

    Based on ComfyUI's native Wan 2.1 I2V node topology. Source generation
    values are read from the database or retained source PNG XMP. Clip FPS,
    frame count and dimensions always come from the original clip metadata.
    The original conditioning image is not recoverable from a generated frame:
    the LoadImage node intentionally has no selected image.
    """
    if not _ct_is_wan21_i2v(meta,resolution):
        raise CTError('cannot confirm original Wan 2.1 14B I2V model')
    width, height = (int(clip[k]) for k in ('width','height'))
    length=int(clip['count'])
    fps=float(clip['fps'])
    if (not 0 < width <= CT_MAX_DIMENSION or
            not 0 < height <= CT_MAX_DIMENSION or
            not 0 < length <= 1_000_000 or
            not _ct_math.isfinite(fps) or not 0 < fps < 10_000):
        raise CTError('invalid source clip dimensions, frame count or frame rate')
    model=str(meta.get('model') or '')
    template_model=('wan2.1_i2v_720p_14B_fp16.safetensors'
                    if '_720p_' in model.casefold()
                    else 'wan2.1_i2v_480p_14B_fp16.safetensors')
    seed=int(meta.get('seed'))
    steps=int(meta.get('steps'))
    cfg=float(meta.get('scale'))
    if not (0 <= seed < (1<<64) and 0 < steps <= 100_000 and
            _ct_math.isfinite(cfg) and 0 <= cfg <= 1000):
        raise CTError('invalid source seed, steps or guidance')
    original_sampler=str(meta.get('sampler') or '')
    warnings=[]
    try:
        sampler,scheduler=sampler_mapping(original_sampler,warnings)
    except ConversionError:
        sampler,scheduler='uni_pc','simple'
        warnings.append('Source sampler has no known ComfyUI mapping; using the native reference baseline.')
    if scheduler=='normal' and 'trailing' in original_sampler.casefold():
        warnings.append('The recorded trailing timestep schedule is not reproduced by KSampler.')
    raw_shift=(meta.get('v2') or {}).get('shift') if isinstance(meta.get('v2'),dict) else None
    if isinstance(raw_shift,(float,int)) and not isinstance(raw_shift,bool) and \
            _ct_math.isfinite(raw_shift) and 0 < raw_shift <= 100:
        shift=float(raw_shift)
        shift_description='Recorded model shift: '+str(raw_shift)
    else:
        shift=8.0
        shift_description='Model shift: 8.0 (native ComfyUI reference default; source shift unavailable)'
    source_note='\n'.join([
        'WAN 2.1 14B IMAGE-TO-VIDEO — SOURCE SETTINGS',
        'Original model: '+model,
        'Positive prompt: '+str(meta.get('c') or ''),
        'Negative prompt: '+str(meta.get('uc') or ''),
        'Seed: '+str(seed),
        'Steps: '+str(steps),
        'Original sampler: '+original_sampler,
        'Mapped ComfyUI sampler / scheduler: '+sampler+' / '+scheduler,
        'Guidance: '+str(cfg),
        'Stored frame count: '+str(length),
        'Frame rate: '+str(fps),
        'Dimensions: '+str(width)+' x '+str(height),
        shift_description,
        '',
        'RECONSTRUCTION NOTES',
        'Select the original input image in LoadImage before execution.',
        'The first generated frame is NOT used as the original input image.',
        'Model, text encoder, vision encoder and VAE loader filenames are',
        'native ComfyUI reference defaults; choose installed files as needed.',
        *warnings,
    ])
    g=VideoGraph()
    g.note('WAN 2.1 I2V — GENERATION DETAILS',source_note,[-1150,0])
    unet=g.add('UNETLoader','Diffusion model',[0,0],[],[('MODEL','MODEL')],
               {'unet_name':template_model,'weight_dtype':'default'})
    cliploader=g.add('CLIPLoader','Wan text encoder',[0,175],[],[('CLIP','CLIP')],
               {'clip_name':'umt5_xxl_fp8_e4m3fn_scaled.safetensors',
                'type':'wan','device':'default'})
    vae=g.add('VAELoader','Wan video VAE',[0,380],[],[('VAE','VAE')],
              {'vae_name':'wan_2.1_vae.safetensors'})
    vision_loader=g.add('CLIPVisionLoader','Vision encoder',[0,550],[],
                        [('CLIP_VISION','CLIP_VISION')],
                        {'clip_name':'clip_vision_h.safetensors'})
    original_image=g.add('LoadImage','Select original I2V image',[0,760],[],
                         [('IMAGE','IMAGE'),('MASK','MASK')],
                         {'image':''},widgets=['','image'])
    pos,neg=g.prompt_pair(cliploader,str(meta.get('c') or ''),
                          str(meta.get('uc') or ''),[440,50],[440,300])
    vision=g.add('CLIPVisionEncode','Encode input image',[440,835],
                 [('clip_vision','CLIP_VISION'),('image','IMAGE')],
                 [('CLIP_VISION_OUTPUT','CLIP_VISION_OUTPUT')],
                 {'crop':'none'})
    g.connect(vision_loader,'CLIP_VISION',vision,'clip_vision')
    g.connect(original_image,'IMAGE',vision,'image')
    conditioning=g.add('WanImageToVideo','Image-to-video conditioning',[860,540],
        [('positive','CONDITIONING'),('negative','CONDITIONING'),('vae','VAE'),
         ('clip_vision_output','CLIP_VISION_OUTPUT'),('start_image','IMAGE')],
        [('positive','CONDITIONING'),('negative','CONDITIONING'),('latent','LATENT')],
        {'width':width,'height':height,'length':length,'batch_size':1})
    for src,port,dst in ((pos,'CONDITIONING','positive'),
                         (neg,'CONDITIONING','negative'),(vae,'VAE','vae'),
                         (vision,'CLIP_VISION_OUTPUT','clip_vision_output'),
                         (original_image,'IMAGE','start_image')):
        g.connect(src,port,conditioning,dst)
    shifted=g.add('ModelSamplingSD3','Wan sampling shift',[860,40],
        [('model','MODEL')],[('MODEL','MODEL')],{'shift':shift})
    g.connect(unet,'MODEL',shifted,'model')
    sampler_node=g.add('KSampler','Generate video latents',[1280,170],
        [('model','MODEL'),('positive','CONDITIONING'),
         ('negative','CONDITIONING'),('latent_image','LATENT')],
        [('LATENT','LATENT')],
        {'seed':seed,'steps':steps,'cfg':cfg,'sampler_name':sampler,
         'scheduler':scheduler,'denoise':1.0},
         widgets=[seed,'fixed',steps,cfg,sampler,scheduler,1.0])
    g.connect(shifted,'MODEL',sampler_node,'model')
    for port in ('positive','negative'):
        g.connect(conditioning,port,sampler_node,port)
    g.connect(conditioning,'latent',sampler_node,'latent_image')
    decoded=g.add('VAEDecode','Decode frames',[1740,310],
        [('samples','LATENT'),('vae','VAE')],[('IMAGE','IMAGE')],{})
    g.connect(sampler_node,'LATENT',decoded,'samples')
    g.connect(vae,'VAE',decoded,'vae')
    g.video_output(decoded,fps,[2110,310],[2470,310],
                   video_title='Assemble video',save_title='Save video',
                   save_has_output=False)
    workflow,api=g.finish()
    return workflow,api,warnings


# Registry keys describe architectures and generation tasks, not individual
# checkpoint filenames. Every entry consumes the same normalized source data.
_CT_VIDEO_TEMPLATE_REGISTRY = {
    ('ltx2_3','t2v'): lambda config: _ct_ltx_family_workflow(
        config,family='LTX-2.3',task='t2v'),
    ('ltx2','t2v'): lambda config: _ct_ltx_family_workflow(
        config,family='LTX-2',task='t2v'),
    ('ltx2','i2v'): lambda config: _ct_ltx_family_workflow(
        config,family='LTX-2',task='i2v'),
    ('wan21_14b','i2v'): lambda config: _ct_wan21_i2v_workflow(
        config['meta'],config['clip'],config['resolution']),
}


def _ct_video_template_key(meta, resolution):
    if _ct_is_wan21_i2v(meta,resolution):
        return ('wan21_14b','i2v')
    if _ct_is_ltx23(meta,resolution):
        return ('ltx2_3','t2v')
    if _ct_is_ltx2(meta,resolution):
        return ('ltx2',_ct_ltx2_generation_task(meta))
    return None


def _ct_video_workflow(meta, clip, frame_index, *, resolution=None, reconstruct=False):
    """Select a registered architecture/task graph or informational Notes.

    Full source metadata remains in an optional first-frame PNG.
    Unsupported video families must not be presented as reconstructed graphs.
    """
    if reconstruct and frame_index == 0:
        key=_ct_video_template_key(meta,resolution)
        if key is not None:
            config=_ct_video_source_configuration(meta,clip,resolution)
            builder=_CT_VIDEO_TEMPLATE_REGISTRY[key]
            return builder(config)
    def wrap(value):
        return '\n'.join(part for line in str(value).splitlines() or ['']
                         for part in _note_wrap(line))

    g = Graph()
    clip_note = (
        'Draw Things video — source frame and clip details\n'
        'Clip ID: %s\nFrame: %s of %s (source zero-based index: %s)\n'
        'Frame rate: %s FPS\nDimensions: %s x %s\nAudio tensor reference: %s\n'
        'Audio: clip-named WAV is available when standalone audio export is explicitly enabled' % (
            clip['id'], frame_index + 1, clip['count'], frame_index,
            clip['fps'], clip['width'], clip['height'], clip['audio_id']))
    generation_frames = meta.get('numFrames')
    if (type(generation_frames) is int and generation_frames != clip['count']):
        clip_note += ('\nHistorical generation numFrames: %s; stored clip length: %s. '
                      'These settings differ; frame positions use the stored clip length.'
                      % (generation_frames, clip['count']))
    g.note('VIDEO FRAME — CLIP DETAILS', wrap(clip_note), (0, 0))
    g.note('SOURCE GENERATION CONFIGURATION', wrap(
        'Model: %s\nSeed: %s\nSteps: %s\nSampler: %s\nGuidance: %s\n'
        'Detailed source data is retained in the optional first-frame workflow PNG' % (
            meta.get('model', ''), meta.get('seed'), meta.get('steps'),
            meta.get('sampler'), meta.get('scale'))), (470, 0))
    g.note('POSITIVE PROMPT', wrap(meta.get('c', '')), (0, 410))
    g.note('NEGATIVE PROMPT', wrap(meta.get('uc', '')), (470, 410))
    g.note('WORKFLOW STATUS — READ ONLY', wrap(
        'The original video diffusion sampling graph was not reconstructed for this frame.\n'
        'Please review conversion details for accuracy before use.\n'
        'Model-specific video architectures require model-specific ComfyUI nodes.\n'
        'Optional first-frame workflow PNGs retain source history and clip FlatBuffers.\n'
        'The embedded video workflow contains the reconstructed node graph.\n'
        'Frame history fps_id is NOT the original clip playback FPS.'), (940, 0))
    wf, api = g.finish()
    return wf, api, []


def _ct_clip_video_metadata(conn, first_row, clip, resolver, filename_prefix, database_name):
    """Build the exact first-frame ComfyUI workflow without decoding a frame.

    The graph is the same one used for optional first-frame workflow PNGs.
    Unsupported architectures remain informational, never falsely executable.
    """
    _, _, _, _, _, history = first_row
    if history['index_in_a_clip'] != 0:
        raise CTError('video workflow requires the original first-frame history')
    prompt, recovered = _ct_missing_prompt_recovery(conn, history)
    meta = _ct_history_metadata(history, prompt, history['negative_text_prompt'] or '',
                                recovered_prompt=recovered)
    resolution = resolver.resolve(str(meta.get('model') or ''))
    workflow, api, _ = _ct_video_workflow(meta, clip, 0, resolution=resolution, reconstruct=True)
    _ct_add_family_to_note(workflow, meta, resolution)
    workflow, api = _ct_polish_workflow(workflow, api, architecture_aware=False)
    workflow, api = _ct_apply_filename_prefix(workflow, api, filename_prefix)
    result = _ct_video_metadata_payload(workflow, api)
    result.update(_ct_video_source_from_database(first_row, clip, meta, database_name))
    return result


def _ct_video_directory_owner(folder, dbname, clip_id):
    """Recognize a previously exported clip from PNG *or* audio provenance.

    A video-only WAV can predate the frames on resumed runs. Its embedded
    CTID chunk is an independent, reliable ownership marker. Empty folders,
    unknown WAVs and unrelated PNGs never prove ownership.
    """
    has_audio = False
    # Current sidecar WAVs use clip names; previous layouts used
    # audio.wav. Both formats are valid ownership proof on a resumed export.
    for wav in folder.glob('*.wav'):
        if wav.is_symlink() or not wav.is_file():
            return None
        owner = _ct_wav_owner(wav)
        if (not isinstance(owner, dict) or
                owner.get('database_name') != dbname or
                owner.get('clip_id') != clip_id or
                owner.get('source') != 'ComfyThings Draw Things clip audio'):
            return None
        has_audio = True
    frames = []
    for path in folder.iterdir():
        if path.suffix.lower() != '.png':
            continue
        if path.is_symlink() or not path.is_file():
            return None
        prov = _ct_provenance_in_file(path)
        if (not isinstance(prov, dict) or
                prov.get('database_name') != dbname or
                prov.get('clip_id') != clip_id or
                prov.get('content_type') not in ('video_frame','video_workflow')):
            return None
        frames.append(path)
    has_mp4 = False
    mp4 = folder / 'video.mp4'
    if mp4.exists() or mp4.is_symlink():
        if mp4.is_symlink() or not mp4.is_file():
            return None
        owner = _ct_mp4_owner(mp4)
        if (not isinstance(owner, dict) or
                owner.get('database_name') != dbname or
                owner.get('clip_id') != clip_id or
                owner.get('source') != 'ComfyThings Draw Things clip MP4'):
            return None
        has_mp4 = True
    if not has_audio and not frames and not has_mp4:
        return None
    return {'audio': has_audio, 'frames': frames, 'mp4': has_mp4}


def _ct_choose_video_directory(root, clip, base_stem, dbname, claimed):
    """Find the clip's owned canonical directory and split-export siblings.

    Older versions put WAV-only original folders alongside _1 folders with
    frames *and another WAV*. Multiple matching WAV ownership markers are
    expected in that case, not a reason to abort the entire export. Prefer
    the owned original unsuffixed directory and reconcile extra WAVs only
    after checking their contents are identical.
    """
    cid = clip['id']
    eligible = []
    for candidate in root.glob(base_stem + '*'):
        suffix = candidate.name[len(base_stem):]
        if suffix != '' and not _ct_re.fullmatch(r'_[1-9]\d*', suffix):
            continue
        if not candidate.is_dir() or candidate.is_symlink() or candidate in claimed:
            continue
        marker = _ct_video_directory_owner(candidate, dbname, cid)
        if marker is not None:
            eligible.append((candidate, marker))
    if eligible:
        # All eligible directories prove exact DB/clip ownership. Deterministic
        # choice ensures that a resumed run never starts using a new folder.
        # The original (no numeric suffix) always wins when available.
        def rank(item):
            name = item[0].name
            suffix = name[len(base_stem):]
            return (0 if not suffix else int(suffix[1:]), name)
        eligible.sort(key=rank)
        primary = eligible[0][0]
        splits = [path for path, _ in eligible[1:]]
        claimed.update(path for path, _ in eligible)
        return primary, splits
    for idx in range(1_000_000):
        name = base_stem + ('' if idx == 0 else '_' + str(idx))
        path = root / name
        if path in claimed or path.exists() or path.is_symlink():
            continue
        claimed.add(path)
        return path, []
    raise CTError('too many video directory collisions for ' + base_stem)


def _ct_migrate_old_workflow_first_frame(videos_root, target_dir, dbname, clip_id,
                                         first_history, *, dry_run=False,
                                         expected_dims=None):
    """Move a verified first-frame PNG to <clip>/<clip>_workflow.png.

    Never mistake an unrelated or corrupted file for an owned export. The
    source PNG's old note-only workflow gets upgraded on the next normal PNG
    export; that metadata change is not a reason to re-decode other frames.
    Ownership includes full source-history lineage, not just the filename.
    """
    old_root=videos_root / 'first_frames'
    if not old_root.is_dir() or old_root.is_symlink():
        return 'none'
    unix_us,lineage,logical,_,_,h=first_history
    expected={'database_name':dbname, 'clip_id':clip_id,
              'frame_index':0,'lineage':lineage,'logical_time':logical,
              'wall_clock_raw':h['wall_clock'],'seed':h['seed']}
    # Compare metadata rather than relying on localized timestamp formatting.
    matches=[]
    for src in old_root.glob('*.png'):
        if src.is_symlink() or not src.is_file():
            continue
        owner=_ct_provenance_in_file(src)
        if owner and owner.get('content_type') in ('video_frame','video_workflow') and _ct_record_key_matches(owner, expected):
            scan=scan_png(src)  # validate PNG chunks and source file identity
            if expected_dims is not None and scan['dims'] != expected_dims:
                raise CTError('legacy first-frame dimensions mismatch: '+str(src))
            matches.append(src)
    if not matches:
        return 'none'
    if len(matches)>1:
        raise CTError('multiple legacy first frames claim clip %s; manual inspection required' % clip_id)
    src=matches[0]
    dst=target_dir / (target_dir.name+'_workflow.png')
    if dst.exists() or dst.is_symlink():
        owner=_ct_provenance_in_file(dst) if dst.is_file() and not dst.is_symlink() else None
        if owner is None or not _ct_record_key_matches(owner, expected):
            raise CTError('unrelated destination blocks workflow migration: '+str(dst))
        # Leave source intact if different: may encode more source-side metadata.
        if not _ct_files_identical(src,dst):
            raise CTError('two nonidentical owned workflow PNGs; refusing to discard: '+str(src))
        if not dry_run:
            src.unlink()
        result='removed duplicate'
    else:
        if not dry_run:
            target_dir.mkdir(parents=True,exist_ok=True)
            _ct_link_or_copy_exclusive(src, dst)
            if not _ct_files_identical(src,dst):
                raise CTError('legacy workflow migration changed PNG bytes: '+str(src))
            src.unlink()
        result='migrated'
    if not dry_run:
        try:
            old_root.rmdir()
        except OSError:
            pass
    return result


def _ct_normalize_legacy_video_audio(folder, dbname, clip_id, *, dry_run=False):
    """Rename only an owned legacy audio.wav to <clip-folder>.wav.

    Called on every export mode, including MP4-only, after old video folders
    are relocated/merged into output_dir/videos/. Source audio remains
    byte-identical and keeps its original timestamps. An interrupted hard-link
    rename is recoverable; conflicting or unrelated WAVs are never replaced.
    """
    legacy = folder / 'audio.wav'
    named = folder / (folder.name + '.wav')
    if not (legacy.exists() or legacy.is_symlink()):
        return 'unchanged'
    if legacy == named or legacy.is_symlink() or not legacy.is_file():
        raise CTError('clip %s: invalid legacy audio.wav; refusing rename' % clip_id)
    owner = _ct_wav_owner(legacy)
    if not (isinstance(owner, dict) and
            owner.get('source') == 'ComfyThings Draw Things clip audio' and
            owner.get('database_name') == dbname and
            owner.get('clip_id') == clip_id):
        raise CTError('clip %s: legacy audio.wav provenance does not match this clip; '
                      'refusing rename' % clip_id)
    if named.exists() or named.is_symlink():
        if (named.is_symlink() or not named.is_file() or
                _ct_wav_owner(named) != owner or
                not _ct_files_identical(legacy, named)):
            raise CTError('clip %s: named audio WAV conflicts with legacy audio.wav; '
                          'refusing automatic replacement' % clip_id)
        if not dry_run:
            legacy.unlink()  # duplicate after interrupted link+unlink
        return 'would-remove-duplicate' if dry_run else 'removed-duplicate'
    if dry_run:
        return 'would-rename'
    _ct_link_or_copy_exclusive(legacy, named)  # exclusive, retains timestamps
    if not _ct_files_identical(legacy, named):
        raise CTError('clip %s: migrated WAV content changed; keeping both files' % clip_id)
    legacy.unlink()
    return 'renamed'


def _ct_files_identical(first, second):
    """Compare whole files in constant memory; do not rely on timestamps."""
    try:
        if (not first.is_file() or not second.is_file() or
                first.is_symlink() or second.is_symlink() or
                first.stat().st_size != second.stat().st_size):
            return False
        with first.open('rb') as left, second.open('rb') as right:
            while True:
                a = left.read(1024 * 1024)
                b = right.read(1024 * 1024)
                if a != b:
                    return False
                if not a:
                    return True
    except OSError:
        return False


def _ct_reunite_video_frames(primary, splits, dbname, clip_id, *, dry_run=False):
    """Reunite verified clip frames and audio from historic _1 directories.

    An older layout sometimes wrote a second audio.wav to the _1 folder. Only identical
    WAVs can be removed automatically. Preflight ALL sources and targets
    before any mutation. A different WAV or conflicting frame aborts safely.
    Use hard links followed by unlink for idempotent, non-overwriting moves.
    """
    migrations = []
    redundant_pngs = []
    redundant_wavs = []
    audio_move = None
    primary_marker = _ct_video_directory_owner(primary, dbname, clip_id)
    if primary_marker is None:
        raise CTError('canonical video directory ownership changed: ' + str(primary))
    primary_wavs = sorted(p for p in primary.iterdir() if p.is_file() and p.suffix.lower() == '.wav') if primary_marker['audio'] else []
    if len(primary_wavs) > 1:
        if any(not _ct_files_identical(primary_wavs[0], w) for w in primary_wavs[1:]):
            raise CTError('clip %s: multiple nonidentical WAVs in canonical folder' % clip_id)
    audio_reference = primary_wavs[0] if primary_wavs else None
    planned_targets = {}

    for split in splits:
        marker = _ct_video_directory_owner(split, dbname, clip_id)
        if marker is None:
            raise CTError('split video directory ownership changed: ' + str(split))
        if marker.get('mp4'):
            raise CTError('clip %s: an additional owned MP4 exists in %s; '
                          'manual inspection required before folder reconciliation' %
                          (clip_id, split))
        if marker['audio']:
            for src_wav in sorted(p for p in split.iterdir() if p.is_file() and p.suffix.lower() == '.wav'):
                if audio_reference is None:
                    audio_reference = src_wav
                    audio_move = (src_wav, primary / (primary.name + '.wav'))
                else:
                    if not _ct_files_identical(audio_reference, src_wav):
                        raise CTError('clip %s: duplicate WAVs differ between %s and %s; '
                                      'no files moved or removed' %
                                      (clip_id, audio_reference.parent.name, split.name))
                    redundant_wavs.append(src_wav)
        for src in marker['frames']:
            dst = primary / src.name
            previous = _ct_provenance_in_file(src)
            if previous is None:
                raise CTError('split PNG provenance disappeared: ' + str(src))
            if dst in planned_targets:
                prior_src, prior_prev = planned_targets[dst]
                if prior_prev != previous:
                    raise CTError('conflicting split PNGs for %s; refusing to merge' % dst)
                if not _ct_files_identical(src, prior_src):
                    raise CTError('same-provenance split PNG files differ; refusing to discard: ' + str(src))
                redundant_pngs.append((src, prior_src))
            elif dst.exists() or dst.is_symlink():
                current = (_ct_provenance_in_file(dst)
                           if dst.is_file() and not dst.is_symlink() else None)
                if current != previous:
                    raise CTError('conflicting destination PNG; refusing to merge: ' + str(dst))
                if not _ct_files_identical(src, dst):
                    raise CTError('same-provenance PNG files differ; refusing to discard: ' + str(src))
                redundant_pngs.append((src, dst))
            else:
                planned_targets[dst] = (src, previous)
                migrations.append((src, dst))

    if dry_run:
        return len(migrations), len(redundant_pngs), len(redundant_wavs)
    for src, dst in ([audio_move] if audio_move else []) + migrations:
        _ct_link_or_copy_exclusive(src, dst)
        src.unlink()
    # Reread before removing redundant files, guarding against modifications
    # after preflight. This also repairs a previous interrupted link+unlink.
    for src, ref in redundant_pngs:
        dst = primary / src.name if ref.parent == primary else ref
        if not dst.exists():
            dst = primary / src.name
        if not _ct_files_identical(src, dst):
            raise CTError('duplicate PNG changed during reconciliation: ' + str(src))
        src.unlink()
    for src in redundant_wavs:
        dst = (audio_move[1] if audio_move is not None else audio_reference)
        if not _ct_files_identical(src, dst):
            raise CTError('duplicate WAV changed during reconciliation: ' + str(src))
        src.unlink()
    for split in splits:
        try:
            split.rmdir()  # no deletion if unknown files remain
        except OSError:
            pass
    return len(migrations), len(redundant_pngs), len(redundant_wavs)


def _ct_windows_filetime_from_unix_us(unix_us):
    """Convert integer Unix microseconds to native Windows 100-ns FILETIME.

    Calculate entirely with integers (no float epoch precision loss). A
    FILETIME is measured from 1601-01-01 UTC, not local wall-clock time.
    """
    value = FILETIME_EPOCH + int(unix_us) * 10
    if not 0 <= value < (1 << 64):
        raise CTError('source timestamp outside native Windows FILETIME range')
    return value


if _ct_sys.platform == 'darwin':
    class _CTAttrList(ctypes.Structure):
        _fields_ = [('bitmapcount', ctypes.c_ushort), ('reserved', ctypes.c_ushort),
                    ('commonattr', ctypes.c_uint), ('volattr', ctypes.c_uint),
                    ('dirattr', ctypes.c_uint), ('fileattr', ctypes.c_uint),
                    ('forkattr', ctypes.c_uint)]

    class _CTTimeSpec(ctypes.Structure):
        _fields_ = [('tv_sec', ctypes.c_long), ('tv_nsec', ctypes.c_long)]

    _CT_LIBC = None
    _CT_FSOPT_NOFOLLOW = 0x00000001

    def _ct_get_setattrlist():
        global _CT_LIBC
        if _CT_LIBC is None:
            libc = ctypes.CDLL('/usr/lib/libSystem.B.dylib', use_errno=True)
            libc.setattrlist.argtypes = (ctypes.c_char_p, ctypes.POINTER(_CTAttrList),
                                         ctypes.c_void_p, ctypes.c_size_t, ctypes.c_uint)
            libc.setattrlist.restype = ctypes.c_int
            _CT_LIBC = libc
        return _CT_LIBC


def _ct_set_created_time(path, unix_us, *, set_birthtime):
    # All three Windows Explorer dates (Created, Modified, Accessed) must
    # follow the original DT generation history.
    path = _ct_Path(path)
    if _ct_os.name == 'nt':
        filetime = _ct_windows_filetime_from_unix_us(unix_us)
        _native_times(path, (filetime, filetime, filetime))
        return
    ns = int(unix_us) * 1000
    try:
        _ct_os.utime(path, ns=(ns, ns), follow_symlinks=False)
    except (NotImplementedError, TypeError):
        _ct_os.utime(path, ns=(ns, ns))
    if set_birthtime and _ct_sys.platform == 'darwin':
        attrs = _CTAttrList(5, 0, 0x00000200, 0, 0, 0, 0)
        sec, micro = divmod(int(unix_us), 1_000_000)
        when = _CTTimeSpec(sec, micro * 1000)
        libc = _ct_get_setattrlist()
        rv = libc.setattrlist(_ct_os.fsencode(path), ctypes.byref(attrs),
                              ctypes.byref(when), ctypes.sizeof(when), _CT_FSOPT_NOFOLLOW)
        if rv != 0:
            raise OSError(ctypes.get_errno(), 'macOS filesystem refused to set Date Created', str(path))
        created = _ct_os.lstat(path)
        if hasattr(created, 'st_birthtime_ns'):
            if abs(created.st_birthtime_ns - ns) > 1000:
                raise OSError('macOS birthtime verification mismatch: ' + str(path))
        elif hasattr(created, 'st_birthtime'):
            if abs(created.st_birthtime - (int(unix_us) / 1_000_000.0)) > 1.0:
                raise OSError('macOS birthtime verification mismatch: ' + str(path))


def _ct_read_only_connection(db, *, check_integrity=True):
    # URI mode=ro: never modify project, WAL or schema; original files must
    # be copied while Draw Things is closed for a coherent WAL snapshot.
    db = _ct_Path(db).resolve()
    if not db.is_file():
        raise CTError('database not found: ' + str(db))
    c = _ct_sqlite3.connect(db.as_uri() + '?mode=ro', uri=True)
    try:
        if check_integrity:
            answer = c.execute('PRAGMA quick_check').fetchone()
            if answer is None or answer[0] != 'ok':
                raise CTError('SQLite quick_check failed: ' + str(answer))
        tables = {x[0] for x in c.execute("SELECT name FROM sqlite_master WHERE type='table'")}
        if not {'tensorhistorynode', 'tensordata', 'tensors', 'texthistorynode'} <= tables:
            raise CTError('unsupported Draw Things database schema')
    except BaseException:
        c.close()
        raise
    return c


def _ct_tensor_index(conn, progress=None):
    """Index source images, marking ambiguous/invalid tensor links as errors.

    Multiple tensors for the same history entry must never be resolved by
    silently taking whichever SQLite row happened to come last.
    """
    idx = {}
    scanned = 0
    for scanned, (lin, logical, slot, blob) in enumerate(
            conn.execute('SELECT __pk0,__pk1,__pk2,p FROM tensordata'), 1):
        if progress is not None and scanned % 256 == 0:
            progress.update(scanned)
        key = (lin, logical)
        if key in idx:
            idx[key] = CTError('ambiguous image tensor references for lineage=%s logical_time=%s'
                               % key)
            continue
        try:
            item = CTFlatTable(blob)
            tensor_id = item.scalar(8, 'q', 0)
            width = item.scalar(5, 'i', 0)
            height = item.scalar(6, 'i', 0)
            if (tensor_id <= 0 or not 0 < width <= CT_MAX_DIMENSION or
                    not 0 < height <= CT_MAX_DIMENSION or
                    width * height > CT_SAFE_TOTAL_PIXELS):
                raise CTError('invalid dimensions or image tensor ID')
            idx[key] = (tensor_id, width, height)
        except Exception as exc:
            idx[key] = CTError('bad image tensor for lineage=%s logical_time=%s: %s'
                               % (lin, logical, exc))
    if progress is not None:
        progress.update(scanned)
    return idx



def _ct_confirm_later_nongenerated_empty_slot_references(
        conn, references, target_key, tensor_id, dimensions, target_history):
    """Confirm all other uses are later, non-generated history markers.

    Conservative association rules cannot select a new output solely when it is
    referenced elsewhere. Draw Things may record a generated output in later
    non-generation history entries (reason=4), with the same missing-ID slot-0
    marker plus the image in slot 1. These records are not competing outputs.

    This fallback never accepts a competing generated history, an earlier
    reference, unknown reason, altered dimensions, extra valid tensor, or
    missing raw history. It cannot establish semantics of arbitrary images;
    it applies only to the narrowly defined structural pattern described above.
    """
    others = references - {target_key}
    if not others:
        return False
    try:
        target_us, _ = _ct_history_timestamp_us(target_history['wall_clock'])
    except (KeyError, ValueError, TypeError, CTError, OverflowError):
        return False
    for other_key in others:
        try:
            rec = conn.execute(
                'SELECT p FROM tensorhistorynode WHERE __pk0=? AND __pk1=?',
                other_key).fetchall()
            if len(rec) != 1:
                return False
            other = CTFlatTable(rec[0][0])
            h = other.dump()
            other_us, _ = _ct_history_timestamp_us(h['wall_clock'])
            if not (h['generated'] is False and h['reason'] == 4
                    and h['clip_id'] == -1 and h['tensor_id'] == 0
                    and h['mask_id'] == 0 and other_us > target_us
                    and (h['original_image_width'], h['original_image_height']) == dimensions
                    and (h['target_image_width'], h['target_image_height']) == dimensions):
                return False
            raw_rows = conn.execute(
                'SELECT __pk2,p FROM tensordata WHERE __pk0=? AND __pk1=?',
                other_key).fetchall()
            if len(raw_rows) != 2 or {row[0] for row in raw_rows} != {0, 1}:
                return False
            slots = {slot: CTFlatTable(blob) for slot, blob in raw_rows}
            empty, image = slots[0], slots[1]
            if not (empty._offset(8) is None and int(empty.scalar(8, 'q', 0)) == 0
                    and (int(empty.scalar(5, 'i', 0)), int(empty.scalar(6, 'i', 0))) == dimensions
                    and image._offset(8) is not None
                    and int(image.scalar(8, 'q', 0)) == tensor_id
                    and (int(image.scalar(5, 'i', 0)), int(image.scalar(6, 'i', 0))) == dimensions):
                return False
        except Exception:
            return False
    return True


def _ct_confirm_strict_append_successor(conn, key, rows, target, references):
    """Optional, narrowly constrained still-output provenance fallback.

    A generated still may have three or more simultaneously present image tensors,
    all carried forward to the immediately following generation.
    Reference counts alone cannot distinguish provenance. In some image-editing sequences, the final slot in the earlier
    history matched that generation's thumbnail, and an immediate successor
    appended a distinct output slot.

    This rule requires a 3+-tensor contiguous, uniform-dimension history
    retained byte-for-byte (by ID and metadata) as the prefix of an immediate
    successor's strictly one-longer sequence.  It never selects candidates in
    unrelated histories, 2-slot histories, rearranged histories, videos,
    histories with source/masks, or when essential evidence is missing.

    The source JPEG is *not* decoded for automated visual recognition; it is
    a historic provenance marker only. The feature remains OPT-IN and
    reports each newly eligible history.  Do not claim that
    a thumbnail's existence proves which pixels it depicts.
    """
    if not (3 <= len(rows) <= 8 and all(row is not None and row[4] for row in rows)):
        return None
    ordered = sorted(rows, key=lambda r: r[0])
    n = len(ordered)
    if [r[0] for r in ordered] != list(range(n)):
        return None
    ids = [r[1] for r in ordered]
    if len(set(ids)) != n:
        return None
    dims = (ordered[-1][2], ordered[-1][3])
    if any((r[2], r[3]) != dims for r in ordered):
        return None
    if any(r[5] for r in ordered):
        return None
    if not (target.get('clip_id') == -1 and target.get('reason') == 1 and
            target.get('tensor_id') == 0 and target.get('mask_id') == 0 and
            target.get('batch_size', 1) == 1 and
            (target.get('target_image_width'), target.get('target_image_height')) == dims and
            (target.get('original_image_width'), target.get('original_image_height')) == dims and
            target.get('data_stored') == n and
            int(target.get('preview_id') or 0) > 0 and
            int(target.get('text_edits') or 0) > 0 and
            int(target.get('text_lineage') or 0) >= 0):
        return None
    successor_key = (key[0], key[1] + 1)
    # Every old tensor is confined to these two histories; another history
    # could indicate that the order is not a simple editing sequence.
    if any(references.get(tid, set()) != {key, successor_key} for tid in ids):
        return None
    try:
        next_raw = conn.execute(
            'SELECT p FROM tensorhistorynode WHERE __pk0=? AND __pk1=?',
            successor_key).fetchall()
        if len(next_raw) != 1:
            return None
        following = CTFlatTable(next_raw[0][0]).dump()
        if not (following.get('generated') is True and
                following.get('clip_id') == -1 and
                following.get('reason') == target.get('reason') and
                following.get('model') == target.get('model') and
                following.get('text_edits') == target.get('text_edits') and
                following.get('text_lineage') == target.get('text_lineage') and
                following.get('tensor_id') == 0 and
                following.get('mask_id') == 0 and
                following.get('batch_size', 1) == 1 and
                (following.get('original_image_width'), following.get('original_image_height')) == dims and
                (following.get('target_image_width'), following.get('target_image_height')) == dims and
                following.get('data_stored') == n + 1 and
                int(following.get('preview_id') or 0) > 0 and
                following.get('preview_id') != target.get('preview_id') and
                following.get('seed') != target.get('seed')):
            return None
        prev_us, _ = _ct_history_timestamp_us(target['wall_clock'])
        next_us, _ = _ct_history_timestamp_us(following['wall_clock'])
        if next_us <= prev_us:
            return None
        # Require a visible editing-state transition in the source history;
        # unchanged framing alone is insufficient provenance.
        if (target.get('content_offset_x'), target.get('content_offset_y'),
                target.get('scale_factor_by_120')) == (
                    following.get('content_offset_x'), following.get('content_offset_y'),
                    following.get('scale_factor_by_120')):
            return None
        next_rows = conn.execute(
            'SELECT __pk2,p FROM tensordata WHERE __pk0=? AND __pk1=? ORDER BY __pk2',
            successor_key).fetchall()
        if len(next_rows) != n + 1 or [r[0] for r in next_rows] != list(range(n+1)):
            return None
        next_slots = []
        for slot, blob in next_rows:
            tab = CTFlatTable(blob)
            tid = int(tab.scalar(8, 'q', 0))
            wh = (int(tab.scalar(5, 'i', 0)), int(tab.scalar(6, 'i', 0)))
            if tid <= 0 or wh != dims or tab._offset(8) is None:
                return None
            next_slots.append((tid, wh))
        if next_slots[:n] != [(r[1], dims) for r in ordered]:
            return None
        added_id = next_slots[-1][0]
        if added_id in ids:
            return None
        # Both original DT thumbnails must still exist.  Existence is *not*
        # a pixel-level image match; confirm the exported result independently.
        for preview_id in (target['preview_id'], following['preview_id']):
            if conn.execute('SELECT 1 FROM thumbnailhistorynode WHERE __pk0=?',
                    (preview_id,)).fetchone() is None:
                return None
        # Indexed BLOB existence, no FPZIP decode and no unindexed full scan.
        if not conn.execute('SELECT length(data) FROM tensors WHERE name=?',
                ('tensor_history_' + str(added_id),)).fetchone()[0] > 0:
            return None
        return ordered[-1]
    except (ValueError, KeyError, TypeError, IndexError, OverflowError,
            _ct_sqlite3.Error, CTError, AttributeError):
        return None


def _ct_resolve_still_tensor_references(conn, index, histories, progress=None, *,
                                        allow_empty_slot=True, placeholder_resolved=None,
                                        shared_placeholder_resolved=None,
                                        allow_editing_append=False, editing_append_resolved=None):
    """Conservatively resolve Draw Things still-image source/output tensors.

    A generation can retain previous/source images alongside its new output.
    Rule A: one globally single-history output candidate in a higher
    slot; ALL lower-slot inputs are reused in other histories.

    Rule B: a generated output can itself be reused in *later* histories.
    It is eligible only when EXACTLY ONE candidate is first seen at the target
    history, all its other references are strictly later histories within the
    same lineage, each competing lower-slot tensor existed before the target
    history, and each source is referenced more often than the output. This
    is checked over the full metadata corpus, not inferred from slot alone.
    If candidates tie or no earlier source exists, leave the record ambiguous.

    Optional Rule C considers ONLY an unresolved 3+-slot history that is
    an exact retained prefix of the immediately next append-one generation,
    with strong matching history/source metadata. It remains OFF by default as a conservative release policy. Never overrides established rules or
    recovered empty-slot choices. No blanket last-slot selection.

    Neither rule guesses pixels, stretches tensors, changes FPZIP values, or
    alters the already resolved single-tensor/video mappings.

    Metadata-only scan: tensordata.p is small FlatBuffers metadata; never read
    tensors.data. Payload existence/length is checked only for finalists via
    indexed SQLite lookups. Guard against unindexed 54GB BLOB table scans.
    """
    # Generated histories in the original list are authoritative for expected
    # dimensions. The strict two-slot fallback and later non-generated
    # reference variant require independent structural corroboration.
    # Do not broaden to arbitrary malformed metadata or slot-order guessing.
    history_by_key = {(lin, logical): h for _, lin, logical, _, _, h in histories}
    targets = {
        (lin, logical) for _, lin, logical, _, _, h in histories
        if h.get('clip_id') == -1 and isinstance(index.get((lin, logical)), CTError)
        and str(index[(lin, logical)]).startswith('ambiguous image tensor references')
    }
    if not targets:
        if progress is not None:
            progress.update(0)
        return {}
    # Check index BEFORE scanning tensordata so we fail fast on unindexed DBs.
    try:
        plan = ' '.join(str(row[3]).upper() for row in conn.execute(
            'EXPLAIN QUERY PLAN SELECT length(data) FROM tensors WHERE name=?',
            ('tensor_history_0',)))
        indexed = 'SEARCH ' in plan and 'SCAN ' not in plan
    except Exception:
        indexed = False
    if not indexed:
        if progress is not None:
            progress.update(0)
        return {}
    # Count distinct history references, not duplicated slot rows.
    references = {}
    candidates = {key: [] for key in targets}
    scanned = 0
    for lin, logical, slot, blob in conn.execute(
            'SELECT __pk0,__pk1,__pk2,p FROM tensordata'):
        scanned += 1
        key = (lin, logical)
        try:
            data = CTFlatTable(blob)
            tid = int(data.scalar(8, 'q', 0))
            width = int(data.scalar(5, 'i', 0))
            height = int(data.scalar(6, 'i', 0))
            valid = (tid > 0 and 0 < width <= CT_MAX_DIMENSION
                     and 0 < height <= CT_MAX_DIMENSION
                     and width * height <= CT_SAFE_TOTAL_PIXELS)
            if valid:
                references.setdefault(tid, set()).add(key)
            if key in targets:
                no_id_field = (data._offset(8) is None if
                               allow_empty_slot and hasattr(data, '_offset') else False)
                candidates[key].append((slot, tid, width, height, valid, no_id_field))
        except Exception:
            if key in targets:
                candidates[key].append(None)
    resolved = {}
    for i, key in enumerate(sorted(targets), 1):
        if progress is not None and (i % 25 == 0 or i == len(targets)):
            progress.update(i)
        rows = candidates[key]
        if not indexed or len(rows) < 2:
            continue
        # Guarded two-record fallback (enabled by default).
        # Slot 0 has an absent tensor ID; slot 1 is the sole valid tensor with
        # the expected dimensions and an indexed payload. Cross-history reuse
        # is accepted ONLY if every other reference is a later non-generated
        # reason-4 marker retaining precisely this empty-ID/slot-1 pattern.
        # Previously resolved associations are not changed.
        if allow_empty_slot and len(rows) == 2 and all(row is not None for row in rows):
            by_slot = {row[0]: row for row in rows}
            empty, candidate = by_slot.get(0), by_slot.get(1)
            h = history_by_key.get(key) or {}
            if (len(by_slot) == 2 and empty is not None and candidate is not None
                    and empty[1] == 0 and empty[5] and not empty[4]
                    and candidate[4] and candidate[1] > 0 and not candidate[5]
                    and (empty[2], empty[3]) == (candidate[2], candidate[3])
                    and h.get('reason') == 1 and h.get('mask_id') == 0
                    # HISTORY_FIELDS names the source tensor 'tensor_id', not
                    # 'source_tensor_id'. The latter is only a report label.
                    and h.get('tensor_id') == 0
                    and (candidate[2], candidate[3]) == (
                        h.get('target_image_width'), h.get('target_image_height'))
                    and (candidate[2], candidate[3]) == (
                        h.get('original_image_width'), h.get('original_image_height'))):
                ref_keys = references.get(candidate[1], set())
                shared_non_generated = (ref_keys != {key}
                    and key in ref_keys and _ct_confirm_later_nongenerated_empty_slot_references(
                        conn, ref_keys, key, candidate[1],
                        (candidate[2], candidate[3]), h))
                if not (ref_keys == {key} or shared_non_generated):
                    continue
                try:
                    payload = conn.execute(
                        'SELECT length(data) FROM tensors WHERE name=?',
                        ('tensor_history_' + str(candidate[1]),)).fetchone()
                except Exception:
                    payload = None
                if payload and isinstance(payload[0], int) and payload[0] > 0:
                    result = (candidate[1], candidate[2], candidate[3])
                    if isinstance(index.get(key), CTError) and str(index[key]).startswith(
                            'ambiguous image tensor references'):
                        index[key] = result
                        resolved[key] = result
                        if placeholder_resolved is not None:
                            placeholder_resolved.add(key)
                        if shared_non_generated and shared_placeholder_resolved is not None:
                            shared_placeholder_resolved.add(key)
                        continue
        if any(row is None or not row[4] for row in rows):
            continue
        # Distinct candidate IDs, consistent metadata, and unambiguous slots.
        ids = {row[1] for row in rows}
        if len(ids) != len(rows) or len({row[0] for row in rows}) != len(rows):
            continue
        novel = [row for row in rows if len(references.get(row[1], ())) == 1]
        reused = [row for row in rows if len(references.get(row[1], ())) >= 2]
        chosen = None
        editing_chosen = False
        if len(novel) == 1 and len(reused) == len(rows) - 1:
            # Unique-output rule: a new output has never been carried into
            # another history, unlike the lower-slot source/reference tensors.
            candidate = novel[0]
            if all(isinstance(row[0], int) and candidate[0] > row[0]
                   for row in reused):
                chosen = candidate
        if chosen is None and len(rows) == 2:
            # Later-reuse rule: a genuine output can be fed into subsequent
            # generations. The first reference is the target; all others
            # MUST be strictly later in the SAME lineage. The competing
            # source must already have appeared before this history.
            # Require its reference count to exceed the output's as an
            # additional corroboration, not as the sole selection criterion.
            eligible = []
            for candidate in rows:
                others = [row for row in rows if row is not candidate]
                if len(others) != 1:
                    continue
                source = others[0]
                if (not isinstance(candidate[0], int) or
                        not isinstance(source[0], int) or
                        candidate[0] <= source[0]):
                    continue
                out_refs = references.get(candidate[1], set())
                source_refs = references.get(source[1], set())
                if (len(out_refs) < 2 or len(source_refs) <= len(out_refs) or
                        key not in out_refs or
                        not all(lin == key[0] and logical > key[1]
                                for lin, logical in out_refs if (lin, logical) != key) or
                        not any(lin == key[0] and logical < key[1] for lin, logical in source_refs)):
                    continue
                eligible.append(candidate)
            if len(eligible) == 1:
                chosen = eligible[0]
        if chosen is None and allow_editing_append:
            h = history_by_key.get(key) or {}
            append_choice = _ct_confirm_strict_append_successor(
                conn, key, rows, h, references)
            if append_choice is not None:
                chosen = append_choice
                editing_chosen = True
        if chosen is None:
            continue
        tid = chosen[1]
        try:
            length = conn.execute(
                'SELECT length(data) FROM tensors WHERE name=?',
                ('tensor_history_' + str(tid),)).fetchone()
        except Exception:
            continue
        if not length or not isinstance(length[0], int) or length[0] <= 0:
            continue
        resolution = (tid, chosen[2], chosen[3])
        # Only replace the expected ambiguity; never overwrite a known image
        # tensor, a video tensor, or another type of error.
        if isinstance(index.get(key), CTError) and str(index[key]).startswith(
                'ambiguous image tensor references'):
            index[key] = resolution
            resolved[key] = resolution
            if editing_chosen and editing_append_resolved is not None:
                editing_append_resolved.add(key)
    return resolved

def _ct_resolve_video_tensor_streams(conn, index, clip_groups, clips, progress=None):
    """Select generated frames from unambiguous, clip-wide tensor *streams*.

    Draw Things may retain one or more I2V source/conditioning images alongside
    each generated frame. All have the same history key, and multiple inputs
    may even have the same dimensions as the generated video (e.g. two 1280x768
    tensors in each history). Ambiguous associations require extra evidence.

    A reliable distinguishing signal is a consistent slot across the COMPLETE
    clip, containing a *different* valid tensor at each frame while competing
    slots contain the same, repeated reference image. We require that pattern;
    no positional 'last slot wins', highest-resolution or arbitrary tie-break.

    Only clips with currently ambiguous associations are rechecked. Existing
    mapping remains unchanged for standalone images and other clips. Resolved
    tuples replace errors in the shared index so workflow/frame PNG generation,
    MP4 fingerprinting and raw-video encoding all use exactly the same tensors.

    This is read-only: SQL only requests tiny FlatBuffer metadata and blob
    length, NEVER tensor payloads. The actual FPZIP stream is decoded later.
    """
    repaired = {}
    scanned_frames = 0
    try:
        plan = conn.execute(
            'EXPLAIN QUERY PLAN SELECT length(data) FROM tensors WHERE name=?',
            ('tensor_history_0',)).fetchall()
        indexed = any('USING' in str(r[-1]).upper() and 'SCAN' not in str(r[-1]).upper() for r in plan)
    except Exception:
        indexed = False
    if not indexed:
        return repaired
    payload_cache = {}
    for cid, rows in clip_groups.items():
        if progress is not None:
            progress.update(scanned_frames)
        scanned_frames += len(rows)
        if not any(isinstance(index.get((r[1], r[2])), Exception) for r in rows):
            continue
        clip = clips[cid]
        dimensions = (clip['width'], clip['height'])
        slots_by_frame = []
        # A clip's frames are already sorted by original index_in_a_clip.
        # Refuse to infer a cross-frame stream on incomplete clip histories.
        if len(rows) != clip['count']:
            continue
        for row in rows:
            lin, logical = row[1:3]
            available = {}
            for slot, blob in conn.execute(
                    'SELECT __pk2,p FROM tensordata WHERE __pk0=? AND __pk1=? '
                    'ORDER BY __pk2', (lin, logical)):
                try:
                    data = CTFlatTable(blob)
                    tid = data.scalar(8, 'q', 0)
                    width = data.scalar(5, 'i', 0)
                    height = data.scalar(6, 'i', 0)
                    if (tid <= 0 or (width, height) != dimensions or
                            width > CT_MAX_DIMENSION or height > CT_MAX_DIMENSION or
                            width * height > CT_SAFE_TOTAL_PIXELS):
                        continue
                    if tid not in payload_cache:
                        # length(data) reads SQLite's BLOB length without
                        # transferring potentially multi-megabyte FPZIP bytes.
                        payload_cache[tid] = conn.execute(
                            'SELECT length(data) FROM tensors WHERE name=?',
                            ('tensor_history_' + str(tid),)).fetchone()
                    if (payload_cache[tid] is None or
                            not payload_cache[tid][0] or payload_cache[tid][0] <= 0):
                        continue
                    # A repeated __pk2 slot would make association ambiguous.
                    if slot in available:
                        available[slot] = None
                    else:
                        available[slot] = tid
                except Exception:
                    # Malformed candidate cannot be used as a generated frame.
                    continue
            slots_by_frame.append(available)
            if progress is not None and len(slots_by_frame) % 64 == 0:
                progress.update(scanned_frames - len(rows) + len(slots_by_frame))
        if not slots_by_frame:
            continue
        # A valid stream must occupy one stable slot in *every* frame.
        shared = set(slots_by_frame[0])
        for frame in slots_by_frame[1:]:
            shared.intersection_update(frame)
        streams = {}
        for slot in shared:
            ids = tuple(frame[slot] for frame in slots_by_frame)
            if all(tid is not None for tid in ids):
                streams[slot] = ids
        if not streams:
            continue
        # Coalesce exact duplicate sequences appearing under different slots.
        # The frame image bytes will be identical; slot position is irrelevant.
        distinct_streams = list(dict.fromkeys(streams.values()))
        if len(distinct_streams) == 1:
            chosen = distinct_streams[0]
        else:
            # Across multi-frame clips the generated images have distinct
            # source tensor IDs; carried-over I2V sources are constant. Only
            # select when exactly one stream has a unique ID in EVERY frame
            # and ALL competing streams are fixed source images. Two moving
            # streams could both be legitimate videos: fail, never guess.
            moving = [ids for ids in distinct_streams
                      if len(set(ids)) == len(rows) and len(rows) > 1]
            nonmoving = [ids for ids in distinct_streams
                         if len(set(ids)) != len(rows)]
            if (len(moving) != 1 or len(nonmoving) != len(distinct_streams) - 1
                    or any(len(set(ids)) != 1 for ids in nonmoving)):
                continue
            chosen = moving[0]
        # A selected multi-frame video must actually vary by frame.  A lone
        # same-size candidate could still be a fixed input/reference tensor,
        # even when other recorded tensors have different dimensions.
        # Reject rather than accidentally encode one source image repeatedly.
        if len(rows) > 1 and len(set(chosen)) != len(rows):
            continue
        for row, tensor_id in zip(rows, chosen):
            key = (row[1], row[2])
            old = index.get(key)
            # Preserve confirmed single-reference records, if any; never
            # rewrite them with a conflicting stream assignment.
            if old is not None and not isinstance(old, Exception) and old != (
                    tensor_id, dimensions[0], dimensions[1]):
                break
        else:
            count = 0
            for row, tensor_id in zip(rows, chosen):
                key = (row[1], row[2])
                if isinstance(index.get(key), Exception):
                    count += 1
                index[key] = (tensor_id, *dimensions)
            repaired[cid] = count
    return repaired


def _ct_decode_pixels(conn, tensor_id, width, height):
    try:
        fpzip = _ct_fpzip()
        np = _ct_np()
    except ImportError as exc:
        raise CTError('image extraction requires: python3 -m pip install numpy fpzip') from exc
    if (not 0 < width <= CT_MAX_DIMENSION or
            not 0 < height <= CT_MAX_DIMENSION or
            width * height > CT_SAFE_TOTAL_PIXELS):
        raise CTError('unreasonable tensor image size')
    meta_row = conn.execute('SELECT length(data) FROM tensors WHERE name=?',
                            ('tensor_history_' + str(tensor_id),)).fetchone()
    if meta_row is None or not meta_row[0] or meta_row[0] <= 0:
        raise CTError('image tensor not found: ' + str(tensor_id))
    # Cap compressed blob size defensively before calling C++ fpzip.decompress.
    if meta_row[0] > max(64 * 1024 * 1024, width * height * 16):
        raise CTError('image tensor blob exceeds safe size limit: ' + str(tensor_id))
    row = conn.execute('SELECT data FROM tensors WHERE name=?', ('tensor_history_' + str(tensor_id),)).fetchone()
    if row is None:
        raise CTError('image tensor not found: ' + str(tensor_id))
    try:
        decompressed = fpzip.decompress(row[0], order='C')
    except Exception as exc:
        raise CTError('FPZIP decode failed for tensor ' + str(tensor_id) + ': ' + str(exc)) from exc
    if decompressed.dtype.kind != 'f':
        raise CTError(f'tensor dtype mismatch for id {tensor_id}: {decompressed.dtype}')
    shape = decompressed.shape
    non_singleton = tuple(d for d in shape if d != 1)
    if (decompressed.size != width * height * 3 or
            (non_singleton not in ((height, width, 3), (height * width * 3,)) and
             shape[-3:] != (height, width, 3))):
        raise CTError(f'tensor shape mismatch for id {tensor_id}: {shape}, expected {height}x{width}x3')
    arr = np.asarray(decompressed, dtype=np.float32).reshape((height, width, 3))
    if not np.isfinite(arr).all():
        raise CTError('image contains non-finite FPZIP values')
    return arr


def _ct_explain_note(note):
    """Improve console explanation; do not change the frozen converter graph."""
    match = re.fullmatch(r'generation size (\d+x\d+) differs from stored PNG (\d+x\d+)', note)
    if match:
        return ('generation-stage resolution ' + match.group(1) +
                '; final stored image resolution ' + match.group(2) +
                ' (full stored resolution exported; downstream processing may explain difference)')
    return note




_CT_BANNER = '░░░░▒▒▒▒▓▓▓▓████ ℂ𝕠𝕞𝕗𝕪𝕋𝕙𝕚𝕟𝕘𝕤 ████▓▓▓▓▒▒▒▒░░░░'


def _ct_console_header(version):
    """Show the Unicode title in a capable interactive terminal.

    Fall back to the versioned ASCII label for logs, redirected output,
    and terminals that cannot encode the title. NO_COLOR disables bold
    but does not remove the visible Unicode banner.
    """
    label = f'ComfyThings {version}'
    out = _ct_sys.stdout
    if not out.isatty() or _ct_os.environ.get('TERM', '') == 'dumb':
        return label
    try:
        _CT_BANNER.encode(out.encoding or 'utf-8', 'strict')
    except (UnicodeError, LookupError):
        return label
    if 'NO_COLOR' in _ct_os.environ:
        return _CT_BANNER
    if _ct_os.name == 'nt' and not (
        _ct_os.environ.get('WT_SESSION') or
        _ct_os.environ.get('ANSICON') or
        _ct_os.environ.get('ConEmuANSI', '').upper() == 'ON' or
        _ct_os.environ.get('TERM', '').startswith(('xterm', 'vt100'))
    ):
        return _CT_BANNER
    return f'\x1b[1m{_CT_BANNER}\x1b[0m'


class _CTProgress:
    """One-line, dependency-free, terminal-adaptive export progress.

    Interactive TTY: a colored Unicode bar where supported, ASCII otherwise;
    log/redirected output: no control characters or artificial progress lines.
    Export errors and recovery warnings remain visible. Informational
    workflow notices are printed only with --verbose, but retained in PNGs.
    """

    def __init__(self, total, *, enabled=True, planned=False, show_detail=False, animate=False):
        self.show_detail = show_detail
        self.total = max(0, total)
        self.done = 0
        self.saved = 0
        self.reused = 0
        self.errors = 0
        self.planned = planned
        self.started = _ct_time.monotonic()
        self.stream = _ct_sys.stdout
        self.active = bool(enabled and self.stream.isatty() and
                           _ct_os.environ.get('TERM', '') != 'dumb')
        self.color = bool(self.active and
                          _ct_os.environ.get('TERM', '') not in ('', 'dumb') and
                          not _ct_os.environ.get('NO_COLOR'))
        if _ct_os.name == 'nt':
            # Legacy Windows consoles can redraw with carriage returns, but
            # ANSI escape codes are not reliably supported without VT mode.
            # Windows Terminal, ConEmu and ANSICON announce ANSI capability.
            self.color = bool(self.color and (
                _ct_os.environ.get('WT_SESSION') or
                _ct_os.environ.get('ANSICON') or
                _ct_os.environ.get('ConEmuANSI', '').upper() == 'ON' or
                _ct_os.environ.get('TERM', '').startswith(('xterm', 'vt100'))))
        try:
            '█▓▒░·⠋⠙⠹⠸⠼⠴⠦⠧⠇⠏'.encode(self.stream.encoding or 'utf-8', 'strict')
            self.unicode = True
        except (UnicodeError, LookupError):
            self.unicode = False
        self._last_width = 0
        self._visible = False
        # Display-only thread: no SQLite, FPZIP, PNG or FFmpeg operations.
        self._draw_lock = _ct_threading.RLock()
        self._anim_stop = _ct_threading.Event()
        self._anim_thread = None
        self._anim_enabled = bool(animate and self.active)
        self._anim_frame = 0
        self._last_detail = ''
        if self._anim_enabled:
            self._anim_thread = _ct_threading.Thread(
                target=self._animate_progress, daemon=True, name='CT-progress-spinner')
            self._anim_thread.start()

    def _animate_progress(self):
        while not self._anim_stop.wait(0.18):
            try:
                with self._draw_lock:
                    if self._visible and self._anim_enabled and self.done < self.total:
                        self._anim_frame += 1
                        self._show_locked(self._last_detail)
            except (OSError, ValueError):
                break

    def _stop_animation(self):
        thread = self._anim_thread
        if thread is not None:
            self._anim_stop.set()
            thread.join()
            self._anim_thread = None
            self._anim_enabled = False

    @staticmethod
    def _elapsed(seconds):
        count = int(max(0, seconds))
        h, remainder = divmod(count, 3600)
        m, sec = divmod(remainder, 60)
        return f'{h:d}:{m:02d}:{sec:02d}' if h else f'{m:02d}:{sec:02d}'

    def _line(self, detail):
        """Compact human-facing progress; diagnostic counts are reported separately."""
        columns = max(10, _ct_shutil.get_terminal_size(fallback=(100, 24)).columns)
        spinner = ''
        if self._anim_enabled and self.done < self.total:
            frames = '⠋⠙⠹⠸⠼⠴⠦⠧⠇⠏' if self.unicode else '|/-\\'
            spinner = ' ' + frames[self._anim_frame % len(frames)]
        available = max(1, columns - 1 - len(spinner))
        ratio = self.done / self.total if self.total else 1.0
        percent = int(ratio * 100)
        summary = f' {percent:>3}%'
        if self.done == self.total:
            summary += '  Complete'
        summary += f' ({self.done}/{self.total})'
        status = ''
        if self.show_detail and detail:
            clean = str(detail).replace('\r', ' ').replace('\n', ' ').replace('\t', ' ')
            room = max(0, available - 17 - len(summary))
            if room >= 14:
                status = ' | ' + clean[:room - 3]
        max_bar = 34 if columns >= 70 else 24
        bar_width = max(1, min(max_bar, available - len(summary) - len(status) - 1))
        filled = max(0, min(bar_width, int(ratio * bar_width)))
        if self.unicode:
            if filled == bar_width or filled < 4:
                head = '█' * filled
            else:
                head = '█' * (filled - 3) + '▓▒░'
            tail = '·' * (bar_width - filled)
        else:
            head = '#' * filled
            if 0 < filled < bar_width:
                head = head[:-1] + '>'
            tail = '.' * (bar_width - filled)
        bar = head + tail
        if self.color:
            hue = ('\x1b[38;5;208m' if self.errors else
                   '\x1b[38;5;82m' if self.done == self.total else
                   '\x1b[38;5;45m')
            bar = (hue + head + '\x1b[0m\x1b[2m' + tail + '\x1b[0m')
        line = ' ' + bar + summary + status + spinner
        visible = 1 + bar_width + len(summary) + len(status) + len(spinner)
        if visible > columns - 1 and not self.color:
            line = line[:max(1, columns - 1)]
            visible = len(line)
        return line, visible

    def _clear_locked(self):
        if not self.active or not self._visible:
            return
        self.stream.write('\r' + ' ' * self._last_width + '\r')
        self.stream.flush()
        self._visible = False

    def clear(self):
        with self._draw_lock:
            self._clear_locked()

    def _show_locked(self, detail):
        line, visible_width = self._line(detail)
        self.stream.write('\r' + line + ' ' * max(0, self._last_width-visible_width))
        self.stream.flush()
        self._last_width = visible_width
        self._visible = True

    def show(self, detail=''):
        if not self.active:
            return
        with self._draw_lock:
            self._last_detail = detail
            self._show_locked(detail)

    def cancel(self):
        """Stop activity without implying progress reached 100%."""
        self._stop_animation()
        self.clear()

    def message(self, text, *, error=False):
        # Clear the progress display so permanent diagnostics aren't overdrawn.
        self.clear()
        print(text, file=_ct_sys.stderr if error else _ct_sys.stdout)

    def advance(self, kind, detail=''):
        with self._draw_lock:
            self.done += 1
            if kind == 'saved':
                self.saved += 1
            elif kind == 'reused':
                self.reused += 1
            elif kind == 'error':
                self.errors += 1
            self._last_detail = detail
            if self.active:
                self._show_locked(detail)

    def finish(self):
        self._stop_animation()
        if self.active:
            with self._draw_lock:
                self._show_locked('Complete')
                self.stream.write('\n')
                self.stream.flush()
                self._visible = False



class _CTActivity:
    """Elapsed-time activity indicator, without a fictional percentage.

    A separate display-only thread keeps the terminal responsive when SQLite
    executes a single long-running C statement (such as PRAGMA quick_check).
    The worker never touches the SQLite connection. No non-TTY animation.
    """
    def __init__(self, label, *, enabled=True):
        self.label = label
        self.stream = _ct_sys.stdout
        self.enabled = bool(enabled and self.stream.isatty() and
                            _ct_os.environ.get('TERM', '') != 'dumb')
        try:
            '⠋⠙⠹⠸⠼⠴⠦⠧⠇⠏'.encode(self.stream.encoding or 'utf-8', 'strict')
            self._chars = '⠋⠙⠹⠸⠼⠴⠦⠧⠇⠏'
        except (UnicodeError, LookupError):
            self._chars = '|/-\\'
        self.started = _ct_time.monotonic()
        self.event = _ct_threading.Event()
        self.thread = None
        self.width = 0
        if self.enabled:
            self.thread = _ct_threading.Thread(target=self._animate, daemon=True)
            self.thread.start()
        else:
            print('    ' + label + '...', flush=True)

    def _animate(self):
        chars = self._chars
        i = 0
        while not self.event.is_set():
            try:
                terminal = _ct_shutil.get_terminal_size(fallback=(100, 24)).columns
                duration = _CTProgress._elapsed(_ct_time.monotonic() - self.started)
                suffix = f' {chars[i % len(chars)]} {duration} elapsed'
                available = max(1, terminal - 5 - len(suffix))
                line = ('    ' + self.label[:available] + suffix)[:max(1, terminal - 1)]
                self.stream.write('\r' + line + ' ' * max(0, self.width - len(line)))
                self.stream.flush()
                self.width = len(line)
                i += 1
            except (OSError, ValueError):
                break
            self.event.wait(0.18)

    def stop(self):
        if self.thread is not None:
            self.event.set()
            self.thread.join()
            try:
                self.stream.write('\r' + ' ' * self.width + '\r')
                self.stream.flush()
            except (OSError, ValueError):
                pass
            self.thread = None


class _CTPreparation:
    """Phase-specific preparation progress; disables animation for logs/verbose."""
    def __init__(self, *, enabled=True):
        self.enabled = enabled
        self.activity = None
        self.bar = None
        self.phase = ''
        self.count = 0

    def begin(self, name, *, total=None):
        self.finish()
        self.phase = name
        if total is None:
            self.activity = _CTActivity(name, enabled=self.enabled)
        else:
            print('    ' + name + '...', flush=True)
            self.bar = _CTProgress(total, enabled=self.enabled)
            self.bar.show()

    def update(self, value):
        if self.bar is not None:
            self.bar.done = min(self.bar.total, value)
            self.bar.show()

    def finish(self):
        # One blank line between completed preparation phases. Keep the phase
        # label and its live progress bar adjacent; never write spacing while a
        # spinner or bar is still active (which would corrupt TTY redraws).
        had_phase = self.activity is not None or self.bar is not None
        if self.activity is not None:
            elapsed = _CTProgress._elapsed(_ct_time.monotonic()-self.activity.started)
            self.activity.stop()
            if self.activity.enabled:
                print(f'    {self.phase}: complete ({elapsed})', flush=True)
            self.activity = None
        if self.bar is not None:
            self.bar.done = self.bar.total
            self.bar.finish()
            self.bar = None
        if had_phase:
            print(flush=True)

    def stop(self):
        # Emergency cleanup without displaying a fictitious 100%.
        if self.activity:
            self.activity.stop()
            self.activity = None
        if self.bar:
            self.bar.cancel()
            self.bar = None


class _CTVideoStatus:
    """One terminal line for clip checking, FFmpeg frames, and verification."""
    def __init__(self, *, enabled=True):
        self.enabled = bool(enabled and _ct_sys.stdout.isatty() and
                            _ct_os.environ.get('TERM', '') != 'dumb')
        self.activity = None
        self.bar = None
        self.description = ''

    def begin(self, cid, ordinal, total, fmt):
        if not self.enabled:
            return
        self.stop()
        self.description = f'Clip {cid} ({ordinal}/{total})'
        self.stage(f'Checking {fmt.upper()}')

    def stage(self, state):
        if not self.enabled:
            return
        if self.bar is not None:
            self.bar.cancel()
            self.bar = None
        if self.activity is not None:
            self.activity.stop()
        self.activity = _CTActivity(f'{self.description} | {state}',enabled=self.enabled)

    def encoding(self, total, fmt):
        if not self.enabled:
            return
        if self.bar is not None:
            self.bar.cancel()
            self.bar = None
        if self.activity is not None:
            self.activity.stop()
            self.activity = None
        self.bar = _CTProgress(total,enabled=self.enabled,show_detail=True,animate=True)
        self.bar.show(f'{self.description} | Encoding {fmt.upper()}')

    @property
    def done(self):
        return self.bar.done if self.bar else 0

    @done.setter
    def done(self, value):
        if self.bar is not None:
            with self.bar._draw_lock:
                self.bar.done = value

    def show(self, detail=''):
        if self.bar is not None:
            self.bar.show(detail)

    def clear(self):
        if self.bar is not None:
            self.bar.clear()

    def stop(self):
        if self.activity is not None:
            self.activity.stop()
            self.activity = None
        if self.bar is not None:
            self.bar.cancel()
            self.bar = None


def _ct_compact_clips(ids):
    """Compress exact clip numbers to e.g. '6-9, 13, 18-26'."""
    ordered = sorted(set(ids))
    spans=[]
    for cid in ordered:
        if spans and cid == spans[-1][-1]+1:
            spans[-1].append(cid)
        else:
            spans.append([cid])
    return ', '.join(str(x[0]) if len(x)==1 else f'{x[0]}-{x[-1]}' for x in spans)


def _ct_diagnostic_report(video_warnings, history_errors, export_errors, *, verbose=False):
    """Consolidate nonfatal diagnostics while retaining exact details in -v."""
    from collections import defaultdict
    counts=defaultdict(list)
    remaining=[]
    for warning in video_warnings:
        match = _CT_DIAG_COUNT_RE.fullmatch(warning)
        if match:
            cid, stored, requested, histories = map(int, match.groups())
            counts[(stored, requested)].append(cid)
        else:
            remaining.append(warning)
    if not (counts or remaining or history_errors or export_errors):
        return
    print('\nDiagnostics:')
    if counts:
        print(f'    Video frame-count discrepancies: {sum(map(len,counts.values()))} clip(s)')
        columns = max(50, _ct_shutil.get_terminal_size(fallback=(100, 24)).columns)
        for (stored, requested), ids in sorted(counts.items()):
            message = (f'      {stored} stored / {requested} requested: '
                       f'{len(ids)} clip(s) ({_ct_compact_clips(ids)})')
            print(textwrap.fill(message, width=columns - 1,
                                subsequent_indent='          ', break_long_words=False))
        print('      Action: Using stored frame counts and original frame indexes.')
    for item in remaining:
        print('    WARNING: ' + item)
    if history_errors:
        print(f'    ERROR: {len(history_errors)} invalid generation history record(s)')
        if verbose:
            for lin, logical, reason in history_errors:
                print(f'      lineage={lin} logical_time={logical}: {reason}')
    if export_errors:
        print(f'    ERROR: {len(export_errors)} export failure(s)')
        ambiguous = []
        other = []
        for label, problem in export_errors:
            matched = _CT_DIAG_KEY_RE.fullmatch(problem.removeprefix('ambiguous image tensor references for '))
            if problem.startswith('ambiguous image tensor references for ') and matched:
                ambiguous.append((int(matched[1]), int(matched[2]), label))
            else:
                other.append((label, problem))
        if ambiguous:
            print(f'      Ambiguous image tensor references: {len(ambiguous)}')
            print('        Affected lineages: ' + _ct_compact_clips(lin for lin,_,_ in ambiguous))
            if verbose:
                for lin,logical,label in ambiguous:
                    print(f'        {label}: lineage={lin} logical_time={logical}')
            else:
                print('        Individual lineage/times: use --verbose')
        # Show non-ambiguity failures even in normal mode; cap lengthy lists.
        for label,problem in other[:20 if not verbose else len(other)]:
            print(f'      {label}: {problem}')
        if not verbose and len(other)>20:
            print(f'      ... {len(other)-20} more; use --verbose for details')
    if verbose:
        for warning in video_warnings:
            print('    DETAIL: ' + warning)


from collections import Counter

# --- Architecture-aware still-image workflow metadata ---
# Exact records from Draw Things developer-managed ModelZoo.swift and
# drawthingsai/community-models definitions (verified 2026-10-18).
# No external model or LoRA registry files are required.
# This is deliberately a *small* authoritative embedded catalog, not a
# guessing engine. Entries refer to DT file identifiers, NOT ComfyUI filenames.
DT_BUILTIN_EXACT = {}

def _ct_builtin_model(filename, family, text_encoder=None, autoencoder=None, clip_encoder=None):
    record = {'file': filename, 'version': family,
              '_origin': 'Draw Things developer-published exact model specification'}
    if text_encoder: record['text_encoder'] = text_encoder
    if autoencoder: record['autoencoder'] = autoencoder
    if clip_encoder: record['clip_encoder'] = clip_encoder
    if filename.casefold() in DT_BUILTIN_EXACT:
        raise ValueError('duplicate built-in model identifier: ' + filename)
    DT_BUILTIN_EXACT[filename.casefold()] = record

for _dt_suffix in ('q8p', 'i8x', 'q6p', 'bf16_q8p', 'bf16_i8x', 'bf16_q6p'):
    _ct_builtin_model('qwen_image_2512_' + _dt_suffix + '.ckpt', 'qwen_image',
                      'qwen_2.5_vl_7b_q8p.ckpt', 'qwen_image_vae_f16.ckpt')
for _dt_name in ('z_image_turbo_1.0_q8p.ckpt', 'z_image_turbo_1.0_i8x.ckpt',
                 'z_image_turbo_1.0_q6p.ckpt', 'z_image_1.0_q8p.ckpt',
                 'z_image_1.0_i8x.ckpt', 'z_image_1.0_q6p.ckpt'):
    _ct_builtin_model(_dt_name, 'z_image', 'qwen_3_vl_4b_instruct_q8p.ckpt',
                      'flux_1_vae_f16.ckpt')
for _dt_name in ('flux_1_dev_q8p.ckpt', 'flux_1_dev_q5p.ckpt'):
    _ct_builtin_model(_dt_name, 'flux1', 't5_xxl_encoder_q6p.ckpt',
                      'flux_1_vae_f16.ckpt', 'clip_vit_l14_f16.ckpt')
for _dt_name in ('flux_2_klein_4b_q8p.ckpt', 'flux_2_klein_4b_i8x.ckpt',
                 'flux_2_klein_4b_q6p.ckpt'):
    # FLUX.2 Klein 4B has its own Qwen3/flux2 text encoder and 128-channel latent.
    _ct_builtin_model(_dt_name, 'flux2_4b', 'qwen_3_4b_q8p.ckpt',
                      'flux_2_vae_f16.ckpt')
del _dt_suffix, _dt_name


# --- Embedded Draw Things model catalog ---
# Build-time tool populates the source rows below from official Swift, curated,
# and uncurated DT registries. This *development snapshot* is intentionally
# incomplete until the build tool has run successfully against all three feeds.
_CT_DT_CATALOG_ROWS_JSON = r'''[{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1001176_jibmixflux_fp8v4canvasgalore_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1002647_pixelwave_flux1schnell03_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1004235_artsydream_v2fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1004320_artsydream_v2fp16_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1006775_iniversemixsfwnsfw_f1drealguofengfp8v20_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1023471_artsydream_v3fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1023964_artsydream_v3fp16_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1024165_ratatoskranimalcreature_v594fp8dev1hybrid_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1031531_iniversemixsfwnsfw_f1drealnsfwguofengv2_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1035832_c4pacitor_av2beta_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1045901_copaxtimeless_fluxrealfast_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1048219_demoncoresfwnsfw_fluxv13_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1050076_fluxmania_i_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1052470_acornisspinningflux_aisf11h8stpchinfx_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1054490_flux1_v10fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1055211_agflux_v21fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1068773_genovaapex_s_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1070930_artsydream_v4fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1071391_artsydream_v4fp16_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1085190_copaxtimeless_xplus2basetrain_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1086868_c4pacitor_sv2alpha_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1087807_redcraftcadsupdatedjun1_revealnsfw_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1093373_redcraftcadsupdatedjun1_rasch1forge_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1095703_ultrarealfinetune_v10_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1095910_agfluxfillnsfwfp8_agfluxfillnsfwv17fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1103485_flux1_v10fp8schnell_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1108227_illustrationjuanerghibli_v10_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1111281_genovaapex_real_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1115605_redcraftcadsupdatedjun1_rasch2_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1123235_c4pacitor_dv2_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1126942_fluxedupfluxnsfw_21_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1134093_copaxtimeless_xplusmix3_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1136364_artsydream_v5fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1136806_artsydream_v5fp16_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1138590_redbluefantasy_fluxv10_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1148473_copaxtimeless_xplusmix3dark_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1159932_colossusprojectflux_v42aio_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1164498_ultrarealfinetune_v20_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1171942_redcraftcadsupdatedjun1_revealultrav35_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1178183_centerfoldflux_v35fp8e54steps_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1181877_project0_v10fp8unetonly_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1182699_fluxedupfluxnsfw_22_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1186008_rayflux_v10_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1187144_8stepscrearthyperflux_v30hyperdevfp8unet_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1193229_jibmixflux_v7pixelheavenbeta_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1201074_redcraftcadsupdatedjun1_turborevealhotfix21_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1209969_genovaapex_plus_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1213097_artsydream_v6fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1213649_artsydream_v6fp16_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1215918_illustrationjuanerghibli_v20_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1217501_copaxtimeless_xplusmix4_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1219311_flux1_v20fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1224657_edgeofreality_v30_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1244250_agflux_v3fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1247362_majicflus_v10_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1249092_project0_v20fp16_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1249359_moxiefusionflux_v141s_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1249496_project0_v20fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1249737_jibmixflux_v72pixelheaven_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1254943_hyperfluxdedistilled_hyper16stepsfp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1255083_hyperfluxdedistilled_hyper8stepsfp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1255371_moxiefusionflux_v141d_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1288366_nepotism_xdit_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1292596_moxiefusionflux_v15s_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1298942_acornisspinningflux_aisfhyper8stepv15_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1305680_fluxedupfluxnsfw_24_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1308101_originbyn0utis_fluxfp8v1_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1308180_artsyvibe_v1fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1308807_artsyvibe_v1fp16_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1315145_8stepscrearthyperflux_v40hyperdevfp8unet_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1315432_redcraftcadsupdatedjun1_newreveal_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1319871_flux1_v30fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1320268_project0_v30artfp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1326315_nepotism_xidit_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1329004_genovaapex_1618experiment_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1338565_copaxtimeless_xpluscartoon_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1344905_redcraftcadsupdatedjun1_rasch3rushreveal_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1355240_jibmixflux_v78cleartextfocus_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1357212_demoncoresfwnsfw_v25helheimprojectaio_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1374658_acornisspinningflux_aisfluxv15_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1389019_jibmixflux_v8accentueightnow_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1413133_ultrarealfinetune_v4_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1442202_flux1_v30papfp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1443922_colossusprojectflux_v50aio_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1445047_redcraftcadsupdatedjun1_f1fillnsfw_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1450688_acornisspinningflux_aisfdedistilledv15_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1451754_project0_real1smfp16_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1453489_moxieflux1ds_v16d_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1454015_ultrarealfinetune_v1_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1462430_colossusprojectflux_v50fp8unet_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1463804_fluxmania_iv_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1466679_fluxedupfluxnsfw_25_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1473409_moxiefusionflux_v16s_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1495910_colossusprojectflux_v44aio_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1505959_msfluxsfwnsfwv3_v3_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1507835_colossusprojectflux_v50aiobehemoth_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1519030_flux1eastfp8_dev_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1519446_flux1eastfp8_fill_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1519790_flux1eastfp8_canny_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1519801_flux1eastfp8_depth_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1539776_fluxmania_v_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1550408_redcraftcadsupdatedjun1_realreveal5_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1576605_redcraftcadsupdatedjun1_reveal5sfwultra_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1591370_project0_real1smv2fp16_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1596255_project0_real1smv2fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1637227_ratatoskranimalcreature_v667fp16_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1637484_ratatoskranimalcreature_v667fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1656743_acornisspinningflux_aisfv169_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1677057_edgeofreality_32beyondreality_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1693152_8stepscrearthyperflux_creartultimate_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1700674_c4pacitor_dv3alpha_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1700814_fluxedupfluxnsfw_40devfp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1703060_colossusprojectflux_v90aio_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1703341_realdream_flux1v1_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1718411_moxiefusionflux_17d_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1742386_moxiefusionflux_v17s_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1745151_redcraftcadsupdatedjun1_redediticedit11_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1755367_jibmixflux_v85consisteight_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1769925_fluxmania_legacy_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1785042_rayflux_v30aio_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1802008_moxieflux1ds_v17s_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1823302_fluxedupfluxnsfw_41_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1831456_genovaapex_genovav2_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1840540_artsyvibe_v2fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1842885_artsyvibe_v2fp16_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1845222_centerfoldflux_v40fp8e5m2_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1846322_colossusprojectflux_v10aiofp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1848909_colossusprojectflux_v10unetonlyfp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1849802_redcraftcadsupdatedjun1_redomniflux1dreamo_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1851709_colossusprojectflux_v10behemothaiofp16_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1855312_colossusprojectflux_v10unetonlyfp16_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1860608_colossusprojectflux_v10bfp8aiobobfp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1868950_gonzalomoxlfluxpony_v03fluxityfp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1875661_project0_real1smv3fp16_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1878051_project0_real1smv3fp8aio_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"1883195_gonzalomoxlfluxpony_v10fluxityfp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"2dn_clip_vit_l14_f16.ckpt","file":"2dn_f16.ckpt","text_encoder":"2dn_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"742904_thearamintaexperiment_flux1a1_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"752959_flux1devasian_v10fp16_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"765642_colorfulasiangirlflux_beta_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"778112_copaxtimeless_xplus1_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"783956_copaxtimeless_xplusunrealfast_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"791130_xehentaianimeflux_03_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"793143_ratatoskranimalcreature_v29_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"795206_fenrisxlflux_fenrisfluxv1fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"796103_jibmixflux_fp16v1_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"801556_copaxtimeless_xplusposes_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"806846_projectgaiaflux1d_v10unet_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"807911_xehentaianimeflux_04_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"808159_bluepencilflux1_v010_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"826571_pixelwave_flux1dev02_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"835047_ratatoskranimalcreature_v40fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"835744_lyhanimeflux_delete_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"845592_c4pacitor_dv1_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"862533_whiteflux1_v10_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"862930_8stepscrearthyperflux_v24hyperdevfp8unet_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"864441_agflux_v10fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"866874_myhumanflux_12train_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"867256_bluepencilflux1_v021_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"869391_stoiqonewrealityfluxsd35_f1dalpha_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"872820_lahmysteriousflux_fluxalpha_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"873136_ratatoskranimalcreature_v41_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"873546_moxiefusionflux_v1328step_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"874291_moxiefusionflux_v132_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"876813_moxiefusionflux_v1318step_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"878315_sdvn11ghibliflux_fp8hyper_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"881836_realflux10b_10bcompactschnell_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"882554_realflux10b_10btransformer_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"883958_moxieflux1ds_v138step_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"884843_agflux_schnellv10fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"885693_myhumanflux_myh11_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"886474_isenganmixflux_vb_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"894590_copaxtimeless_stylemix1fluxdevfp16_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"897489_stoiqoafroditefluxxl_f1dalpha_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"897535_copaxtimeless_stylemix1fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"905329_moxieflux1ds_flux1d8step_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"905879_moxieflux1ds_flux1s8step_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"907183_copaxtimeless_xplus2_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"913024_moxiefusionflux_v1338step_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"915279_realflux10b_10btransformerdev_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"918242_jibmixflux_fp8v2electric_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"930403_8stepscrearthyperflux_v26hyperdevfp8unet_f16.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"930403_8stepscrearthyperflux_v26hyperdevfp8unet_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"931988_colossusprojectflux_v10allinonefp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"932231_moxiefusionflux_v1348step_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"940696_colossusprojectflux_v10fp16unetonly_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"943051_moxiefusionflux_v134_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"947686_fluxedupfluxnsfw_10_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"949363_c4pacitor_dv11_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"951641_xueronecyantencolor_fluxv10_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"954181_c4pacitor_sv11_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"954640_copaxtimeless_xplusmix1_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"959302_fluxrealistic_fluxrealisticsamayv2_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"962412_copaxtimeless_xplusmix1fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"966095_iniversemixsfwnsfw_flux1dnsfwfp8v10_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"971579_colossusprojectflux_v20allinoneexp_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"973626_iniversemixsfwnsfw_flux1dnsfwfp16v12_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"974825_artsydream_v1fp16_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"974932_artsydream_v1fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"975743_copaxtimeless_stylemix2_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"978066_c4pacitor_av2alpha_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"979329_stoiqonewrealityfluxsd35_f1dalphatwo_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"980131_atomixfluxunet_v10_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"982160_copaxtimeless_xplusmix2_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"985269_moxiefusionflux_v135_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"986682_moxieflux1ds_v14_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"987485_acornisspinningflux_aisfluxdedistilled_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"988886_verusvision10b_10btransformer_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"989443_myhumanflux_myh13_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"991687_myhumanflux_myh13fp8_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"992642_pixelwave_flux1dev03_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"996001_colossusprojectflux_21dedistilledaioexp_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"agga_s_utopia__illustrious_sdxl_clip_vit_l14_f16.ckpt","file":"agga_s_utopia__illustrious_sdxl_f16.ckpt","text_encoder":"agga_s_utopia__illustrious_sdxl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"aloeveras_simpmaker_3k1_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"amanatsu_illustrious_clip_vit_l14_f16.ckpt","file":"amanatsu_illustrious_f16.ckpt","text_encoder":"amanatsu_illustrious_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"analog_v1_f16.ckpt","text_encoder":"analog_v1_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"anillustrious_clip_vit_l14_f16.ckpt","file":"anillustrious_f16.ckpt","text_encoder":"anillustrious_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"anima_aesthetic_1.1_f16.ckpt","file":"anima_aesthetic_1.1_f16.ckpt","text_encoder":"qwen_3_0.6b_q8p.ckpt","version":"cosmos2_5_2b"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"anima_aesthetic_1.1_i8x.ckpt","file":"anima_aesthetic_1.1_i8x.ckpt","text_encoder":"qwen_3_0.6b_q8p.ckpt","version":"cosmos2_5_2b"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"anima_aesthetic_1.1_q8p.ckpt","file":"anima_aesthetic_1.1_q8p.ckpt","text_encoder":"qwen_3_0.6b_q8p.ckpt","version":"cosmos2_5_2b"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"anima_base_1.0_f16.ckpt","file":"anima_base_1.0_f16.ckpt","text_encoder":"qwen_3_0.6b_q8p.ckpt","version":"cosmos2_5_2b"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"anima_base_1.0_i8x.ckpt","file":"anima_base_1.0_i8x.ckpt","text_encoder":"qwen_3_0.6b_q8p.ckpt","version":"cosmos2_5_2b"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"anima_base_1.0_q8p.ckpt","file":"anima_base_1.0_q8p.ckpt","text_encoder":"qwen_3_0.6b_q8p.ckpt","version":"cosmos2_5_2b"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"anima_turbo_1.0_f16.ckpt","file":"anima_turbo_1.0_f16.ckpt","text_encoder":"qwen_3_0.6b_q8p.ckpt","version":"cosmos2_5_2b"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"anima_turbo_1.0_i8x.ckpt","file":"anima_turbo_1.0_i8x.ckpt","text_encoder":"qwen_3_0.6b_q8p.ckpt","version":"cosmos2_5_2b"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"anima_turbo_1.0_q8p.ckpt","file":"anima_turbo_1.0_q8p.ckpt","text_encoder":"qwen_3_0.6b_q8p.ckpt","version":"cosmos2_5_2b"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"animagine_xl_v3.1_clip_vit_l14_f16.ckpt","file":"animagine_xl_v3.1_f16.ckpt","text_encoder":"animagine_xl_v3.1_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"animagine_xl_v3.1_clip_vit_l14_f16.ckpt","file":"animagine_xl_v3.1_q6p_q8p.ckpt","text_encoder":"animagine_xl_v3.1_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","clip_encoder":"open_clip_vit_h14_visual_proj_f16.ckpt","file":"animatelcm_svd_xt_v1.1_f16.ckpt","text_encoder":"open_clip_vit_h14_vision_model_f16.ckpt","version":"svd_i2v"},{"_origin":"Draw Things curated models.json","clip_encoder":"open_clip_vit_h14_visual_proj_f16.ckpt","file":"animatelcm_svd_xt_v1.1_q6p_q8p.ckpt","text_encoder":"open_clip_vit_h14_vision_model_f16.ckpt","version":"svd_i2v"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"animij_clip_vit_l14_f16.ckpt","file":"animij_f16.ckpt","text_encoder":"animij_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"anisora_v2_i2v_wan_2.1_14b_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"anisora_v2_i2v_wan_2.1_14b_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"anisora_v3.1_i2v_wan_2.1_14b_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"anisora_v3.1_i2v_wan_2.1_14b_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"anisora_v3.2_i2v_wan_2.2_a14b_hne_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"anisora_v3.2_i2v_wan_2.2_a14b_hne_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"anisora_v3.2_i2v_wan_2.2_a14b_lne_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"anisora_v3.2_i2v_wan_2.2_a14b_lne_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"anything_v3_vae_f16.ckpt","file":"anything_v3_f16.ckpt","text_encoder":"anything_v3_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","file":"arcane_v3_f16.ckpt","text_encoder":"arcane_v3_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"artofura_furry_mix_clip_vit_l14_f16.ckpt","file":"artofura_furry_mix_f16.ckpt","text_encoder":"artofura_furry_mix_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"artsy_vibe_v1_q5p_svd.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"artsy_vibe_v1_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"asian_realism_by_stable_yogi_pony_clip_vit_l14_f16.ckpt","file":"asian_realism_by_stable_yogi_pony_f16.ckpt","text_encoder":"asian_realism_by_stable_yogi_pony_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"aungir_aungir_t6a4_1405004_clip_vit_l14_f16.ckpt","file":"aungir_aungir_t6a4_1405004_f16.ckpt","text_encoder":"aungir_aungir_t6a4_1405004_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"aungir_aungir_t6ao4.5_1723632_clip_vit_l14_f16.ckpt","file":"aungir_aungir_t6ao4.5_1723632_f16.ckpt","text_encoder":"aungir_aungir_t6ao4.5_1723632_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"sdxl_vae_v1.0_f16.ckpt","file":"auraflow_v0.1_q5p.ckpt","text_encoder":"pile_t5_xl_encoder_q8p.ckpt","version":"auraflow"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"sdxl_vae_v1.0_f16.ckpt","file":"auraflow_v0.1_q8p.ckpt","text_encoder":"pile_t5_xl_encoder_q8p.ckpt","version":"auraflow"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"sdxl_vae_v1.0_f16.ckpt","file":"auraflow_v0.2_q5p.ckpt","text_encoder":"pile_t5_xl_encoder_q8p.ckpt","version":"auraflow"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"sdxl_vae_v1.0_f16.ckpt","file":"auraflow_v0.2_q8p.ckpt","text_encoder":"pile_t5_xl_encoder_q8p.ckpt","version":"auraflow"},{"_origin":"Draw Things curated models.json","file":"balloonart_v1_f16.ckpt","text_encoder":"balloonart_v1_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"big_love_clip_vit_l14_f16.ckpt","file":"big_love_f16.ckpt","text_encoder":"big_love_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"bismuth_illustrious_mix_clip_vit_l14_f16.ckpt","file":"bismuth_illustrious_mix_f16.ckpt","text_encoder":"bismuth_illustrious_mix_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"blendermix_clip_vit_l14_f16.ckpt","file":"blendermix_f16.ckpt","text_encoder":"blendermix_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"boleromixillustrious_clip_vit_l14_f16.ckpt","file":"boleromixillustrious_f16.ckpt","text_encoder":"boleromixillustrious_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"candied_anime_illustriousxl_clip_vit_l14_f16.ckpt","file":"candied_anime_illustriousxl_f16.ckpt","text_encoder":"candied_anime_illustriousxl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_1_hd_annealed_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_1_hd_annealed_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_1_hd_r0.1_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_1_hd_r0.1_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v38_detail_calibrated_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v38_detail_calibrated_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v39_detail_calibrated_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v39_detail_calibrated_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v40_detail_calibrated_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v40_detail_calibrated_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v41_detail_calibrated_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v41_detail_calibrated_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v42_detail_calibrated_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v42_detail_calibrated_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v43_detail_calibrated_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v43_detail_calibrated_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v44_detail_calibrated_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v44_detail_calibrated_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v45_detail_calibrated_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v45_detail_calibrated_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v46_detail_calibrated_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v46_detail_calibrated_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v47_detail_calibrated_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v47_detail_calibrated_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v48_detail_calibrated_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"chroma_v48_detail_calibrated_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"chronoedit_14b_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"chronoedit_14b_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"circusmix_clip_vit_l14_f16.ckpt","file":"circusmix_f16.ckpt","text_encoder":"circusmix_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"classicanim_v1_f16.ckpt","text_encoder":"classicanim_v1_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"colorfulxl_v6.0_clip_vit_l14_f16.ckpt","file":"colorfulxl_v6.0_f16.ckpt","text_encoder":"colorfulxl_v6.0_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"colorfulxl_v6.0_clip_vit_l14_f16.ckpt","file":"colorfulxl_v6.0_q6p_q8p.ckpt","text_encoder":"colorfulxl_v6.0_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"copax_pony_xl_clip_vit_l14_f16.ckpt","file":"copax_pony_xl_f16.ckpt","text_encoder":"copax_pony_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"counterfeit_v3.0_f16.ckpt","text_encoder":"counterfeit_v3.0_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","file":"counterfeit_v3.0_q6p_q8p.ckpt","text_encoder":"counterfeit_v3.0_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"crow___pony_qp_clip_vit_l14_f16.ckpt","file":"crow___pony_qp_f16.ckpt","text_encoder":"crow___pony_qp_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"cyberillustrious_cyberrealistic_clip_vit_l14_f16.ckpt","file":"cyberillustrious_cyberrealistic_f16.ckpt","text_encoder":"cyberillustrious_cyberrealistic_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"cyberpunk_anime_f16.ckpt","text_encoder":"cyberpunk_anime_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","file":"cyberrealistic_f16.ckpt","text_encoder":"cyberrealistic_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"cyberrealistic_flux_v2.5_f16.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"cyberrealistic_flux_v2.5_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"cyberrealistic_pony_catalyst_clip_vit_l14_f16.ckpt","file":"cyberrealistic_pony_catalyst_f16.ckpt","text_encoder":"cyberrealistic_pony_catalyst_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"cyberrealistic_pony_semi_realistic_clip_vit_l14_f16.ckpt","file":"cyberrealistic_pony_semi_realistic_f16.ckpt","text_encoder":"cyberrealistic_pony_semi_realistic_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"cyberrealistic_pony_v8.5_1478064_clip_vit_l14_f16.ckpt","file":"cyberrealistic_pony_v8.5_1478064_f16.ckpt","text_encoder":"cyberrealistic_pony_v8.5_1478064_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"cyberrealistic_pony_v8_1346181_clip_vit_l14_f16.ckpt","file":"cyberrealistic_pony_v8_1346181_f16.ckpt","text_encoder":"cyberrealistic_pony_v8_1346181_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"cyberrealistic_pony_v9.0_alt_1_1691220_clip_vit_l14_f16.ckpt","file":"cyberrealistic_pony_v9.0_alt_1_1691220_f16.ckpt","text_encoder":"cyberrealistic_pony_v9.0_alt_1_1691220_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"cyberrealistic_xl_clip_vit_l14_f16.ckpt","file":"cyberrealistic_xl_f16.ckpt","text_encoder":"cyberrealistic_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"deliberate_v2_q6p_q8p.ckpt","text_encoder":"deliberate_v2_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"devmode_v0.3_turbo_q5p_svd.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"devmode_v0.3_turbo_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"dhxl_v1.0_clip_vit_l14_f16.ckpt","file":"dhxl_v1.0_f16.ckpt","text_encoder":"dhxl_v1.0_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"disney_pixar_cartoon_type_b_q6p_q8p.ckpt","text_encoder":"disney_pixar_cartoon_type_b_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"dixar_clip_vit_l14_f16.ckpt","file":"dixar_f16.ckpt","text_encoder":"dixar_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"dnd_30000_f16.ckpt","text_encoder":"dnd_30000_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","file":"dnd_classes_and_species_f16.ckpt","text_encoder":"dnd_classes_and_species_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"dreamisoa_remix_clip_vit_l14_f16.ckpt","file":"dreamisoa_remix_f16.ckpt","text_encoder":"dreamisoa_remix_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"dreamshaper_v8_f16.ckpt","text_encoder":"dreamshaper_v8_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","file":"dreamshaper_v8_q6p_q8p.ckpt","text_encoder":"dreamshaper_v8_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"dreamshaper_xl_v2.1_turbo_clip_vit_l14_f16.ckpt","file":"dreamshaper_xl_v2.1_turbo_f16.ckpt","text_encoder":"dreamshaper_xl_v2.1_turbo_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"dreamshaper_xl_v2.1_turbo_clip_vit_l14_f16.ckpt","file":"dreamshaper_xl_v2.1_turbo_q6p_q8p.ckpt","text_encoder":"dreamshaper_xl_v2.1_turbo_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"duchaiten_cool_age_clip_vit_l14_f16.ckpt","file":"duchaiten_cool_age_f16.ckpt","text_encoder":"duchaiten_cool_age_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"duchaiten_noobai_cinematic_clip_vit_l14_f16.ckpt","file":"duchaiten_noobai_cinematic_f16.ckpt","text_encoder":"duchaiten_noobai_cinematic_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"duchaiten_noobai_clip_vit_l14_f16.ckpt","file":"duchaiten_noobai_f16.ckpt","text_encoder":"duchaiten_noobai_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"duchaiten_pony_real_clip_vit_l14_f16.ckpt","file":"duchaiten_pony_real_f16.ckpt","text_encoder":"duchaiten_pony_real_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"duchaiten_pony_xl_no_score_v5.2_706363_clip_vit_l14_f16.ckpt","file":"duchaiten_pony_xl_no_score_v5.2_706363_f16.ckpt","text_encoder":"duchaiten_pony_xl_no_score_v5.2_706363_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"duchaiten_pony_xl_no_score_v6.0_817261_clip_vit_l14_f16.ckpt","file":"duchaiten_pony_xl_no_score_v6.0_817261_f16.ckpt","text_encoder":"duchaiten_pony_xl_no_score_v6.0_817261_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"editijon_k_pop_clip_vit_l14_f16.ckpt","file":"editijon_k_pop_f16.ckpt","text_encoder":"editijon_k_pop_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"eldenring_v3_f16.ckpt","text_encoder":"eldenring_v3_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"epicrealism_xl_clip_vit_l14_f16.ckpt","file":"epicrealism_xl_f16.ckpt","text_encoder":"epicrealism_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"eri_lumenveil_v1_illustrious_nai_clip_vit_l14_f16.ckpt","file":"eri_lumenveil_v1_illustrious_nai_f16.ckpt","text_encoder":"eri_lumenveil_v1_illustrious_nai_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"ernie_image_f16.ckpt","text_encoder":"ministral_3_3b_f16.ckpt","version":"ernie_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_2_vae_f16.ckpt","file":"ernie_image_i8x.ckpt","text_encoder":"ministral_3_3b_q8p.ckpt","version":"ernieimage"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_2_vae_f16.ckpt","file":"ernie_image_q6p.ckpt","text_encoder":"ministral_3_3b_q8p.ckpt","version":"ernieimage"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_2_vae_f16.ckpt","file":"ernie_image_q8p.ckpt","text_encoder":"ministral_3_3b_q8p.ckpt","version":"ernieimage"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"ernie_image_turbo_f16.ckpt","text_encoder":"ministral_3_3b_f16.ckpt","version":"ernie_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_2_vae_f16.ckpt","file":"ernie_image_turbo_i8x.ckpt","text_encoder":"ministral_3_3b_q8p.ckpt","version":"ernieimage"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_2_vae_f16.ckpt","file":"ernie_image_turbo_q6p.ckpt","text_encoder":"ministral_3_3b_q8p.ckpt","version":"ernieimage"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_2_vae_f16.ckpt","file":"ernie_image_turbo_q8p.ckpt","text_encoder":"ministral_3_3b_q8p.ckpt","version":"ernieimage"},{"_origin":"Draw Things curated models.json","file":"f222_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"fantasm_pony_xl_clip_vit_l14_f16.ckpt","file":"fantasm_pony_xl_f16.ckpt","text_encoder":"fantasm_pony_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"five_stars_illustrious_1.0_1398525_clip_vit_l14_f16.ckpt","file":"five_stars_illustrious_1.0_1398525_f16.ckpt","text_encoder":"five_stars_illustrious_1.0_1398525_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"five_stars_illustrious_4.0_1657020_clip_vit_l14_f16.ckpt","file":"five_stars_illustrious_4.0_1657020_f16.ckpt","text_encoder":"five_stars_illustrious_4.0_1657020_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"flux_1_canny_dev_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"flux_1_canny_dev_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"flux_1_depth_dev_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"flux_1_depth_dev_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"flux_1_dev_de_distill_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"flux_1_dev_de_distill_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"flux_1_dev_f16.ckpt","text_encoder":"t5_xxl_encoder_f16.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"flux_1_dev_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"flux_1_dev_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"flux_1_fill_dev_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"flux_1_fill_dev_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"flux_1_kontext_dev_f16.ckpt","text_encoder":"t5_xxl_encoder_f16.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"flux_1_kontext_dev_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"flux_1_kontext_dev_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"flux_1_krea_dev_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"flux_1_krea_dev_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"flux_1_schnell_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"flux_1_schnell_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_dev_f16.ckpt","text_encoder":"mistral_small_3.2_24b_instruct_2506_f16.ckpt","version":"flux2"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_dev_i8x.ckpt","text_encoder":"mistral_small_3.2_24b_instruct_2506_q8p.ckpt","version":"flux2"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_dev_q6p.ckpt","text_encoder":"mistral_small_3.2_24b_instruct_2506_q8p.ckpt","version":"flux2"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_dev_q8p.ckpt","text_encoder":"mistral_small_3.2_24b_instruct_2506_q8p.ckpt","version":"flux2"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_klein_4b_f16.ckpt","text_encoder":"qwen_3_4b_f16.ckpt","version":"flux2_4b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_klein_4b_i8x.ckpt","text_encoder":"qwen_3_4b_q8p.ckpt","version":"flux2_4b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_klein_4b_q6p.ckpt","text_encoder":"qwen_3_4b_q8p.ckpt","version":"flux2_4b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_klein_4b_q8p.ckpt","text_encoder":"qwen_3_4b_q8p.ckpt","version":"flux2_4b"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_klein_9b_f16.ckpt","text_encoder":"qwen_3_8b_f16.ckpt","version":"flux2_9b"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_klein_9b_i8x.ckpt","text_encoder":"qwen_3_8b_q8p.ckpt","version":"flux2_9b"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_klein_9b_kv_f16.ckpt","text_encoder":"qwen_3_8b_f16.ckpt","version":"flux2_9b"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_klein_9b_kv_i8x.ckpt","text_encoder":"qwen_3_8b_q8p.ckpt","version":"flux2_9b"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_klein_9b_kv_q6p.ckpt","text_encoder":"qwen_3_8b_q8p.ckpt","version":"flux2_9b"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_klein_9b_kv_q8p.ckpt","text_encoder":"qwen_3_8b_q8p.ckpt","version":"flux2_9b"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_klein_9b_q6p.ckpt","text_encoder":"qwen_3_8b_q8p.ckpt","version":"flux2_9b"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_klein_9b_q8p.ckpt","text_encoder":"qwen_3_8b_q8p.ckpt","version":"flux2_9b"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_klein_base_4b_f16.ckpt","text_encoder":"qwen_3_4b_f16.ckpt","version":"flux2_4b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_klein_base_4b_i8x.ckpt","text_encoder":"qwen_3_4b_q8p.ckpt","version":"flux2_4b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_klein_base_4b_q6p.ckpt","text_encoder":"qwen_3_4b_q8p.ckpt","version":"flux2_4b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_klein_base_4b_q8p.ckpt","text_encoder":"qwen_3_4b_q8p.ckpt","version":"flux2_4b"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_klein_base_9b_f16.ckpt","text_encoder":"qwen_3_8b_f16.ckpt","version":"flux2_9b"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_klein_base_9b_i8x.ckpt","text_encoder":"qwen_3_8b_q8p.ckpt","version":"flux2_9b"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_klein_base_9b_q6p.ckpt","text_encoder":"qwen_3_8b_q8p.ckpt","version":"flux2_9b"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_2_klein_base_9b_q8p.ckpt","text_encoder":"qwen_3_8b_q8p.ckpt","version":"flux2_9b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_3_klein_base_i8x.ckpt","text_encoder":"qwen_3_vl_4b_instruct_i8x.ckpt","version":"flux3_5b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_3_klein_i8x.ckpt","text_encoder":"qwen_3_vl_4b_instruct_i8x.ckpt","version":"flux3_5b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_2_vae_f16.ckpt","file":"flux_3_klein_q8p.ckpt","text_encoder":"qwen_3_vl_4b_instruct_i8x.ckpt","version":"flux3_5b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"fooocus_inpaint_sd_xl_v2.6_f16.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sdxlbase"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"fooocus_inpaint_sd_xl_v2.6_q6p_q8p.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sdxlbase"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"furrytoonmix_clip_vit_l14_f16.ckpt","file":"furrytoonmix_f16.ckpt","text_encoder":"furrytoonmix_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"getphat_flux_reality_nsfw_v11_softcore_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","file":"ghibli_v1_f16.ckpt","text_encoder":"ghibli_v1_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","file":"hassanblend_v1.5.1.2_f16.ckpt","text_encoder":"hassanblend_v1.5.1.2_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"long_clip_vit_l14_f16.ckpt","file":"hidream_e1_1_f16.ckpt","text_encoder":"llama_3.1_8b_instruct_f16.ckpt","version":"hidream_i1"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"long_clip_vit_l14_f16.ckpt","file":"hidream_e1_1_q5p.ckpt","text_encoder":"llama_3.1_8b_instruct_q8p.ckpt","version":"hidreami1"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"long_clip_vit_l14_f16.ckpt","file":"hidream_e1_1_q8p.ckpt","text_encoder":"llama_3.1_8b_instruct_q8p.ckpt","version":"hidreami1"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"long_clip_vit_l14_f16.ckpt","file":"hidream_e1_full_q5p.ckpt","text_encoder":"llama_3.1_8b_instruct_q8p.ckpt","version":"hidreami1"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"long_clip_vit_l14_f16.ckpt","file":"hidream_e1_full_q8p.ckpt","text_encoder":"llama_3.1_8b_instruct_q8p.ckpt","version":"hidreami1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"long_clip_vit_l14_f16.ckpt","file":"hidream_i1_dev_f16.ckpt","text_encoder":"llama_3.1_8b_instruct_f16.ckpt","version":"hidream_i1"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"long_clip_vit_l14_f16.ckpt","file":"hidream_i1_dev_i8x.ckpt","text_encoder":"llama_3.1_8b_instruct_q8p.ckpt","version":"hidreami1"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"long_clip_vit_l14_f16.ckpt","file":"hidream_i1_dev_q5p.ckpt","text_encoder":"llama_3.1_8b_instruct_q8p.ckpt","version":"hidreami1"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"long_clip_vit_l14_f16.ckpt","file":"hidream_i1_dev_q8p.ckpt","text_encoder":"llama_3.1_8b_instruct_q8p.ckpt","version":"hidreami1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"long_clip_vit_l14_f16.ckpt","file":"hidream_i1_fast_f16.ckpt","text_encoder":"llama_3.1_8b_instruct_f16.ckpt","version":"hidream_i1"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"long_clip_vit_l14_f16.ckpt","file":"hidream_i1_fast_i8x.ckpt","text_encoder":"llama_3.1_8b_instruct_q8p.ckpt","version":"hidreami1"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"long_clip_vit_l14_f16.ckpt","file":"hidream_i1_fast_q5p.ckpt","text_encoder":"llama_3.1_8b_instruct_q8p.ckpt","version":"hidreami1"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"long_clip_vit_l14_f16.ckpt","file":"hidream_i1_fast_q8p.ckpt","text_encoder":"llama_3.1_8b_instruct_q8p.ckpt","version":"hidreami1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"long_clip_vit_l14_f16.ckpt","file":"hidream_i1_full_f16.ckpt","text_encoder":"llama_3.1_8b_instruct_f16.ckpt","version":"hidream_i1"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"long_clip_vit_l14_f16.ckpt","file":"hidream_i1_full_i8x.ckpt","text_encoder":"llama_3.1_8b_instruct_q8p.ckpt","version":"hidreami1"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"long_clip_vit_l14_f16.ckpt","file":"hidream_i1_full_q5p.ckpt","text_encoder":"llama_3.1_8b_instruct_q8p.ckpt","version":"hidreami1"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"long_clip_vit_l14_f16.ckpt","file":"hidream_i1_full_q8p.ckpt","text_encoder":"llama_3.1_8b_instruct_q8p.ckpt","version":"hidreami1"},{"_origin":"Draw Things curated models.json","file":"hna_3dkx_1.1_f16.ckpt","text_encoder":"hna_3dkx_1.1_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"homosimile_xl_pony__illustrious__noobai_clip_vit_l14_f16.ckpt","file":"homosimile_xl_pony__illustrious__noobai_f16.ckpt","text_encoder":"homosimile_xl_pony__illustrious__noobai_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"hoseki_lustrousmix_illustriousxl_clip_vit_l14_f16.ckpt","file":"hoseki_lustrousmix_illustriousxl_f16.ckpt","text_encoder":"hoseki_lustrousmix_illustriousxl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"hoseki_lustrousmix_pony_xl_clip_vit_l14_f16.ckpt","file":"hoseki_lustrousmix_pony_xl_f16.ckpt","text_encoder":"hoseki_lustrousmix_pony_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"hs_ultrahd_cg_clip_vit_l14_f16.ckpt","file":"hs_ultrahd_cg_f16.ckpt","text_encoder":"hs_ultrahd_cg_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"hunyuan_video_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"hunyuan_video_t2v_720p_q5p_svd.ckpt","text_encoder":"llava_llama_3_8b_v1.1_q8p.ckpt","version":"hunyuan_video"},{"_origin":"Draw Things curated models.json","autoencoder":"hunyuan_video_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"hunyuan_video_t2v_720p_q8p.ckpt","text_encoder":"llava_llama_3_8b_v1.1_q8p.ckpt","version":"hunyuan_video"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"icatcher_cartoon_clip_vit_l14_f16.ckpt","file":"icatcher_cartoon_f16.ckpt","text_encoder":"icatcher_cartoon_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"icatcher_cartoon_clip_vit_l14_f16.ckpt","file":"icatcher_cartoon_q6p_q8p.ckpt","text_encoder":"icatcher_cartoon_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"icatcher_realistic_clip_vit_l14_f16.ckpt","file":"icatcher_realistic_f16.ckpt","text_encoder":"icatcher_realistic_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"icatcher_realistic_clip_vit_l14_f16.ckpt","file":"icatcher_realistic_q6p_q8p.ckpt","text_encoder":"icatcher_realistic_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"icedcoffeeil_clip_vit_l14_f16.ckpt","file":"icedcoffeeil_f16.ckpt","text_encoder":"icedcoffeeil_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"ideogram_4_fast_i6x.ckpt","text_encoder":"qwen_3_vl_8b_instruct_q8p.ckpt","version":"ideogram_4"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"ideogram_4_fast_i8x.ckpt","text_encoder":"qwen_3_vl_8b_instruct_q8p.ckpt","version":"ideogram_4"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"ideogram_4_fast_q6p.ckpt","text_encoder":"qwen_3_vl_8b_instruct_q8p.ckpt","version":"ideogram_4"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"ideogram_4_fast_q8p.ckpt","text_encoder":"qwen_3_vl_8b_instruct_q8p.ckpt","version":"ideogram_4"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"ideogram_4_i6x.ckpt","text_encoder":"qwen_3_vl_8b_instruct_q8p.ckpt","version":"ideogram_4"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"ideogram_4_i8x.ckpt","text_encoder":"qwen_3_vl_8b_instruct_q8p.ckpt","version":"ideogram_4"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"ideogram_4_instant_i6x.ckpt","text_encoder":"qwen_3_vl_8b_instruct_q8p.ckpt","version":"ideogram_4"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"ideogram_4_instant_i8x.ckpt","text_encoder":"qwen_3_vl_8b_instruct_q8p.ckpt","version":"ideogram_4"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"ideogram_4_instant_q6p.ckpt","text_encoder":"qwen_3_vl_8b_instruct_q8p.ckpt","version":"ideogram_4"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"ideogram_4_instant_q8p.ckpt","text_encoder":"qwen_3_vl_8b_instruct_q8p.ckpt","version":"ideogram_4"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"ideogram_4_q6p.ckpt","text_encoder":"qwen_3_vl_8b_instruct_q8p.ckpt","version":"ideogram_4"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_2_vae_f16.ckpt","file":"ideogram_4_q8p.ckpt","text_encoder":"qwen_3_vl_8b_instruct_q8p.ckpt","version":"ideogram_4"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"iffymix_xl_clip_vit_l14_f16.ckpt","file":"iffymix_xl_f16.ckpt","text_encoder":"iffymix_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"illumiyume_xl_illustrious_clip_vit_l14_f16.ckpt","file":"illumiyume_xl_illustrious_f16.ckpt","text_encoder":"illumiyume_xl_illustrious_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"illustrij_clip_vit_l14_f16.ckpt","file":"illustrij_f16.ckpt","text_encoder":"illustrij_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"illustrij_genv1_clip_vit_l14_f16.ckpt","file":"illustrij_genv1_f16.ckpt","text_encoder":"illustrij_genv1_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"illustrij_genv1_clip_vit_l14_f16.ckpt","file":"illustrij_genv1_q6p_q8p.ckpt","text_encoder":"illustrij_genv1_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"illustrious_black_magic_illustrious_noob_more_clip_vit_l14_f16.ckpt","file":"illustrious_black_magic_illustrious_noob_more_f16.ckpt","text_encoder":"illustrious_black_magic_illustrious_noob_more_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"illustrious_gehenna_illustrious_checkpoint_clip_vit_l14_f16.ckpt","file":"illustrious_gehenna_illustrious_checkpoint_f16.ckpt","text_encoder":"illustrious_gehenna_illustrious_checkpoint_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"illustrious_realism_by_klaabu_clip_vit_l14_f16.ckpt","file":"illustrious_realism_by_klaabu_f16.ckpt","text_encoder":"illustrious_realism_by_klaabu_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"illustrious_xl_clip_vit_l14_f16.ckpt","file":"illustrious_xl_f16.ckpt","text_encoder":"illustrious_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"illustrious_xl_personal_merge_noob_v_pred0.5_test_merge_updated_clip_vit_l14_f16.ckpt","file":"illustrious_xl_personal_merge_noob_v_pred0.5_test_merge_updated_f16.ckpt","text_encoder":"illustrious_xl_personal_merge_noob_v_pred0.5_test_merge_updated_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"inbetweij___no.04_clip_vit_l14_f16.ckpt","file":"inbetweij___no.04_f16.ckpt","text_encoder":"inbetweij___no.04_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"inbetweij___no.04_clip_vit_l14_f16.ckpt","file":"inbetweij___no.04_q6p_q8p.ckpt","text_encoder":"inbetweij___no.04_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"indigo_furry_mix_xl_clip_vit_l14_f16.ckpt","file":"indigo_furry_mix_xl_f16.ckpt","text_encoder":"indigo_furry_mix_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"indigo_void_furry_fused_xl_furry_noobai_noobai_v1.7_1569147_clip_vit_l14_f16.ckpt","file":"indigo_void_furry_fused_xl_furry_noobai_noobai_v1.7_1569147_f16.ckpt","text_encoder":"indigo_void_furry_fused_xl_furry_noobai_noobai_v1.7_1569147_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"indigo_void_furry_fused_xl_furry_noobai_noobai_v1.8_1731573_clip_vit_l14_f16.ckpt","file":"indigo_void_furry_fused_xl_furry_noobai_noobai_v1.8_1731573_f16.ckpt","text_encoder":"indigo_void_furry_fused_xl_furry_noobai_noobai_v1.8_1731573_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"indigo_void_furry_vpred_furry_noobai_v_pred_clip_vit_l14_f16.ckpt","file":"indigo_void_furry_vpred_furry_noobai_v_pred_f16.ckpt","text_encoder":"indigo_void_furry_vpred_furry_noobai_v_pred_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"inkpunk_v2_f16.ckpt","text_encoder":"inkpunk_v2_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","file":"instruct_pix2pix_22000_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"ionsyx_clip_vit_l14_f16.ckpt","file":"ionsyx_f16.ckpt","text_encoder":"ionsyx_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"jib_mix_pony_realistic_clip_vit_l14_f16.ckpt","file":"jib_mix_pony_realistic_f16.ckpt","text_encoder":"jib_mix_pony_realistic_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"jib_mix_realistic_xl_clip_vit_l14_f16.ckpt","file":"jib_mix_realistic_xl_f16.ckpt","text_encoder":"jib_mix_realistic_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"juggernaut_reborn_f16.ckpt","text_encoder":"juggernaut_reborn_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","file":"juggernaut_reborn_q6p_q8p.ckpt","text_encoder":"juggernaut_reborn_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"juggernaut_xl_ragnarok_clip_vit_l14_f16.ckpt","file":"juggernaut_xl_ragnarok_f16.ckpt","text_encoder":"juggernaut_xl_ragnarok_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"juggernaut_xl_ragnarok_clip_vit_l14_f16.ckpt","file":"juggernaut_xl_ragnarok_q6p_q8p.ckpt","text_encoder":"juggernaut_xl_ragnarok_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"juggernaut_xl_v9_clip_vit_l14_f16.ckpt","file":"juggernaut_xl_v9_f16.ckpt","text_encoder":"juggernaut_xl_v9_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"juggernaut_xl_v9_lightning_clip_vit_l14_f16.ckpt","file":"juggernaut_xl_v9_lightning_f16.ckpt","text_encoder":"juggernaut_xl_v9_lightning_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"juggernaut_xl_v9_lightning_clip_vit_l14_f16.ckpt","file":"juggernaut_xl_v9_lightning_q6p_q8p.ckpt","text_encoder":"juggernaut_xl_v9_lightning_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"juggernaut_xl_v9_clip_vit_l14_f16.ckpt","file":"juggernaut_xl_v9_q6p_q8p.ckpt","text_encoder":"juggernaut_xl_v9_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"juggernaut_xl_x_clip_vit_l14_f16.ckpt","file":"juggernaut_xl_x_f16.ckpt","text_encoder":"juggernaut_xl_x_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"juggernaut_xl_x_clip_vit_l14_f16.ckpt","file":"juggernaut_xl_x_q6p_q8p.ckpt","text_encoder":"juggernaut_xl_x_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"jujumix_clip_vit_l14_f16.ckpt","file":"jujumix_f16.ckpt","text_encoder":"jujumix_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"kageillustrious_illustrious_xl_clip_vit_l14_f16.ckpt","file":"kageillustrious_illustrious_xl_f16.ckpt","text_encoder":"kageillustrious_illustrious_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"kandinsky_movq_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"kandinsky_f16.ckpt","text_encoder":"xlm_roberta_f16.ckpt","version":"kandinsky21"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"kantanmix_xlillustrious_clip_vit_l14_f16.ckpt","file":"kantanmix_xlillustrious_f16.ckpt","text_encoder":"kantanmix_xlillustrious_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"kft_requiem_fur_a_dream_illustrious_semi_real_checkpoint_clip_vit_l14_f16.ckpt","file":"kft_requiem_fur_a_dream_illustrious_semi_real_checkpoint_f16.ckpt","text_encoder":"kft_requiem_fur_a_dream_illustrious_semi_real_checkpoint_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"konanmix_noobai_xl_illustriousxl_clip_vit_l14_f16.ckpt","file":"konanmix_noobai_xl_illustriousxl_f16.ckpt","text_encoder":"konanmix_noobai_xl_illustriousxl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"koronemix_illustrious_clip_vit_l14_f16.ckpt","file":"koronemix_illustrious_f16.ckpt","text_encoder":"koronemix_illustrious_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"krea_2_raw_i4x.ckpt","file":"krea_2_raw_i4x.ckpt","text_encoder":"qwen_3_vl_4b_q8p.ckpt","version":"krea_2"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"krea_2_raw_i8x.ckpt","file":"krea_2_raw_i8x.ckpt","text_encoder":"qwen_3_vl_4b_q8p.ckpt","version":"krea_2"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"krea_2_raw_q6p.ckpt","file":"krea_2_raw_q6p.ckpt","text_encoder":"qwen_3_vl_4b_q8p.ckpt","version":"krea_2"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"krea_2_raw_q8p.ckpt","file":"krea_2_raw_q8p.ckpt","text_encoder":"qwen_3_vl_4b_q8p.ckpt","version":"krea_2"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"krea_2_turbo_i4x.ckpt","file":"krea_2_turbo_i4x.ckpt","text_encoder":"qwen_3_vl_4b_q8p.ckpt","version":"krea_2"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"krea_2_turbo_i6x.ckpt","file":"krea_2_turbo_i6x.ckpt","text_encoder":"qwen_3_vl_4b_q8p.ckpt","version":"krea_2"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"krea_2_turbo_i8x.ckpt","file":"krea_2_turbo_i8x.ckpt","text_encoder":"qwen_3_vl_4b_q8p.ckpt","version":"krea_2"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"krea_2_turbo_q6p.ckpt","file":"krea_2_turbo_q6p.ckpt","text_encoder":"qwen_3_vl_4b_q8p.ckpt","version":"krea_2"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"krea_2_turbo_q8p.ckpt","file":"krea_2_turbo_q8p.ckpt","text_encoder":"qwen_3_vl_4b_q8p.ckpt","version":"krea_2"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","file":"kwai_kolors_1.0_f16.ckpt","text_encoder":"chatglm3_6b_q6p_q8p.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","file":"kwai_kolors_1.0_q6p_q8p.ckpt","text_encoder":"chatglm3_6b_q6p_q8p.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","file":"kwai_kolors_inpainting_1.0_f16.ckpt","text_encoder":"chatglm3_6b_q6p_q8p.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","file":"kwai_kolors_inpainting_1.0_q6p_q8p.ckpt","text_encoder":"chatglm3_6b_q6p_q8p.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"like_reality_pony_by_ethanar_clip_vit_l14_f16.ckpt","file":"like_reality_pony_by_ethanar_f16.ckpt","text_encoder":"like_reality_pony_by_ethanar_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"lox_s_souls_mix_prisma__clip_vit_l14_f16.ckpt","file":"lox_s_souls_mix_prisma__f16.ckpt","text_encoder":"lox_s_souls_mix_prisma__open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"ltx_2.3_audio_video_vae_f16.ckpt","clip_encoder":"ltx_2.3_22b_dev_f16.ckpt","file":"ltx_2.3_22b_dev_f16.ckpt","text_encoder":"gemma_3_12b_it_qat_f16.ckpt","version":"ltx2_3"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"ltx_2.3_audio_video_vae_f16.ckpt","clip_encoder":"ltx_2.3_22b_dev_i8x.ckpt","file":"ltx_2.3_22b_dev_i8x.ckpt","text_encoder":"gemma_3_12b_it_qat_q8p.ckpt","version":"ltx2_3"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"ltx_2.3_audio_video_vae_f16.ckpt","clip_encoder":"ltx_2.3_22b_dev_q6p.ckpt","file":"ltx_2.3_22b_dev_q6p.ckpt","text_encoder":"gemma_3_12b_it_qat_q8p.ckpt","version":"ltx2_3"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"ltx_2.3_audio_video_vae_f16.ckpt","clip_encoder":"ltx_2.3_22b_dev_q8p.ckpt","file":"ltx_2.3_22b_dev_q8p.ckpt","text_encoder":"gemma_3_12b_it_qat_q8p.ckpt","version":"ltx2_3"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"ltx_2.3_audio_video_vae_f16.ckpt","clip_encoder":"ltx_2.3_22b_distilled_1.1_i8x.ckpt","file":"ltx_2.3_22b_distilled_1.1_i8x.ckpt","text_encoder":"gemma_3_12b_it_qat_q8p.ckpt","version":"ltx2_3"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"ltx_2.3_audio_video_vae_f16.ckpt","clip_encoder":"ltx_2.3_22b_distilled_1.1_q6p.ckpt","file":"ltx_2.3_22b_distilled_1.1_q6p.ckpt","text_encoder":"gemma_3_12b_it_qat_q8p.ckpt","version":"ltx2_3"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"ltx_2.3_audio_video_vae_f16.ckpt","clip_encoder":"ltx_2.3_22b_distilled_1.1_q8p.ckpt","file":"ltx_2.3_22b_distilled_1.1_q8p.ckpt","text_encoder":"gemma_3_12b_it_qat_q8p.ckpt","version":"ltx2_3"},{"_origin":"Draw Things curated models.json","autoencoder":"ltx_2.3_audio_video_vae_f16.ckpt","clip_encoder":"ltx_2.3_22b_distilled_f16.ckpt","file":"ltx_2.3_22b_distilled_f16.ckpt","text_encoder":"gemma_3_12b_it_qat_f16.ckpt","version":"ltx2_3"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"ltx_2.3_audio_video_vae_f16.ckpt","clip_encoder":"ltx_2.3_22b_distilled_i8x.ckpt","file":"ltx_2.3_22b_distilled_i8x.ckpt","text_encoder":"gemma_3_12b_it_qat_q8p.ckpt","version":"ltx2_3"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"ltx_2.3_audio_video_vae_f16.ckpt","clip_encoder":"ltx_2.3_22b_distilled_q6p.ckpt","file":"ltx_2.3_22b_distilled_q6p.ckpt","text_encoder":"gemma_3_12b_it_qat_q8p.ckpt","version":"ltx2_3"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"ltx_2.3_audio_video_vae_f16.ckpt","clip_encoder":"ltx_2.3_22b_distilled_q8p.ckpt","file":"ltx_2.3_22b_distilled_q8p.ckpt","text_encoder":"gemma_3_12b_it_qat_q8p.ckpt","version":"ltx2_3"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"ltx_2_audio_video_vae_f16.ckpt","clip_encoder":"ltx_2_19b_dev_q6p.ckpt","file":"ltx_2_19b_dev_q6p.ckpt","text_encoder":"gemma_3_12b_it_qat_q8p.ckpt","version":"ltx2"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"ltx_2_audio_video_vae_f16.ckpt","clip_encoder":"ltx_2_19b_dev_q8p.ckpt","file":"ltx_2_19b_dev_q8p.ckpt","text_encoder":"gemma_3_12b_it_qat_q8p.ckpt","version":"ltx2"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"ltx_2_audio_video_vae_f16.ckpt","clip_encoder":"ltx_2_19b_distilled_q6p.ckpt","file":"ltx_2_19b_distilled_q6p.ckpt","text_encoder":"gemma_3_12b_it_qat_q8p.ckpt","version":"ltx2"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"ltx_2_audio_video_vae_f16.ckpt","clip_encoder":"ltx_2_19b_distilled_q8p.ckpt","file":"ltx_2_19b_distilled_q8p.ckpt","text_encoder":"gemma_3_12b_it_qat_q8p.ckpt","version":"ltx2"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"lunargrapemix_illustrious_clip_vit_l14_f16.ckpt","file":"lunargrapemix_illustrious_f16.ckpt","text_encoder":"lunargrapemix_illustrious_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"lvngvncnt_v2_f16.ckpt","text_encoder":"lvngvncnt_v2_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"madly_mix_ver_nightnoob_clip_vit_l14_f16.ckpt","file":"madly_mix_ver_nightnoob_f16.ckpt","text_encoder":"madly_mix_ver_nightnoob_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"majicmix_realistic_v7_f16.ckpt","text_encoder":"majicmix_realistic_v7_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","file":"majicmix_realistic_v7_q6p_q8p.ckpt","text_encoder":"majicmix_realistic_v7_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","file":"mdjrny_v4_f16.ckpt","text_encoder":"mdjrny_v4_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"meichidarkmix_reload_clip_vit_l14_f16.ckpt","file":"meichidarkmix_reload_f16.ckpt","text_encoder":"meichidarkmix_reload_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"minimax_h3_vae_f16.ckpt","file":"minimax_h3_fl2va_i4x.ckpt","text_encoder":"qwen_3_vl_32b_50_i8x.ckpt","version":"minimax_h3"},{"_origin":"Draw Things curated models.json","autoencoder":"minimax_h3_vae_f16.ckpt","file":"minimax_h3_fl2va_i8x.ckpt","text_encoder":"qwen_3_vl_32b_50_i8x.ckpt","version":"minimax_h3"},{"_origin":"Draw Things curated models.json","autoencoder":"minimax_h3_vae_f16.ckpt","file":"minimax_h3_fl2va_q6p.ckpt","text_encoder":"qwen_3_vl_32b_50_i8x.ckpt","version":"minimax_h3"},{"_origin":"Draw Things curated models.json","autoencoder":"minimax_h3_vae_f16.ckpt","file":"minimax_h3_fl2va_q8p.ckpt","text_encoder":"qwen_3_vl_32b_50_i8x.ckpt","version":"minimax_h3"},{"_origin":"Draw Things curated models.json","autoencoder":"minimax_h3_vae_f16.ckpt","file":"minimax_h3_ref2va_i4x.ckpt","text_encoder":"qwen_3_vl_32b_50_i8x.ckpt","version":"minimax_h3"},{"_origin":"Draw Things curated models.json","autoencoder":"minimax_h3_vae_f16.ckpt","file":"minimax_h3_ref2va_i8x.ckpt","text_encoder":"qwen_3_vl_32b_50_i8x.ckpt","version":"minimax_h3"},{"_origin":"Draw Things curated models.json","autoencoder":"minimax_h3_vae_f16.ckpt","file":"minimax_h3_ref2va_q6p.ckpt","text_encoder":"qwen_3_vl_32b_50_i8x.ckpt","version":"minimax_h3"},{"_origin":"Draw Things curated models.json","autoencoder":"minimax_h3_vae_f16.ckpt","file":"minimax_h3_ref2va_q8p.ckpt","text_encoder":"qwen_3_vl_32b_50_i8x.ckpt","version":"minimax_h3"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","file":"minisd_v1.4_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"miruku_clip_vit_l14_f16.ckpt","file":"miruku_f16.ckpt","text_encoder":"miruku_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"mistoon_anime_clip_vit_l14_f16.ckpt","file":"mistoon_anime_f16.ckpt","text_encoder":"mistoon_anime_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"modi_v1_f16.ckpt","text_encoder":"modi_v1_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"mol_keun_mix_clip_vit_l14_f16.ckpt","file":"mol_keun_mix_f16.ckpt","text_encoder":"mol_keun_mix_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"molcajetemix_noobil_clip_vit_l14_f16.ckpt","file":"molcajetemix_noobil_f16.ckpt","text_encoder":"molcajetemix_noobil_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"nevolution_sdxl_v2_anim_1733673_clip_vit_l14_f16.ckpt","file":"nevolution_sdxl_v2_anim_1733673_f16.ckpt","text_encoder":"nevolution_sdxl_v2_anim_1733673_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"nevolution_sdxl_v2_base_1645671_clip_vit_l14_f16.ckpt","file":"nevolution_sdxl_v2_base_1645671_f16.ckpt","text_encoder":"nevolution_sdxl_v2_base_1645671_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"nitro_v1_f16.ckpt","text_encoder":"nitro_v1_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"noobai_xl_nai_xl_clip_vit_l14_f16.ckpt","file":"noobai_xl_nai_xl_f16.ckpt","text_encoder":"noobai_xl_nai_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"nostramix_clip_vit_l14_f16.ckpt","file":"nostramix_f16.ckpt","text_encoder":"nostramix_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"nova_3dcg_xl_clip_vit_l14_f16.ckpt","file":"nova_3dcg_xl_f16.ckpt","text_encoder":"nova_3dcg_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"nova_animal_xl_illustrious_v3.0_1634769_clip_vit_l14_f16.ckpt","file":"nova_animal_xl_illustrious_v3.0_1634769_f16.ckpt","text_encoder":"nova_animal_xl_illustrious_v3.0_1634769_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"nova_animal_xl_v4.0_1028888_clip_vit_l14_f16.ckpt","file":"nova_animal_xl_v4.0_1028888_f16.ckpt","text_encoder":"nova_animal_xl_v4.0_1028888_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"nova_anime3d_xl_clip_vit_l14_f16.ckpt","file":"nova_anime3d_xl_f16.ckpt","text_encoder":"nova_anime3d_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"nova_anime_xl_clip_vit_l14_f16.ckpt","file":"nova_anime_xl_f16.ckpt","text_encoder":"nova_anime_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"nova_asian_xl_clip_vit_l14_f16.ckpt","file":"nova_asian_xl_f16.ckpt","text_encoder":"nova_asian_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"nova_cross_xl_clip_vit_l14_f16.ckpt","file":"nova_cross_xl_f16.ckpt","text_encoder":"nova_cross_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"nova_flat_xl_clip_vit_l14_f16.ckpt","file":"nova_flat_xl_f16.ckpt","text_encoder":"nova_flat_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"nova_furry_xl_illustrious_v6a_1625975_clip_vit_l14_f16.ckpt","file":"nova_furry_xl_illustrious_v6a_1625975_f16.ckpt","text_encoder":"nova_furry_xl_illustrious_v6a_1625975_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"nova_furry_xl_illustrious_v6b_1626156_clip_vit_l14_f16.ckpt","file":"nova_furry_xl_illustrious_v6b_1626156_f16.ckpt","text_encoder":"nova_furry_xl_illustrious_v6b_1626156_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"nova_furry_xl_illustrious_v7a_1759909_clip_vit_l14_f16.ckpt","file":"nova_furry_xl_illustrious_v7a_1759909_f16.ckpt","text_encoder":"nova_furry_xl_illustrious_v7a_1759909_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"nova_furry_xl_illustrious_v7b_1760102_clip_vit_l14_f16.ckpt","file":"nova_furry_xl_illustrious_v7b_1760102_f16.ckpt","text_encoder":"nova_furry_xl_illustrious_v7b_1760102_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"nova_orange_xl_v7.0_1525944_clip_vit_l14_f16.ckpt","file":"nova_orange_xl_v7.0_1525944_f16.ckpt","text_encoder":"nova_orange_xl_v7.0_1525944_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"nova_orange_xl_v9.0_1701002_clip_vit_l14_f16.ckpt","file":"nova_orange_xl_v9.0_1701002_f16.ckpt","text_encoder":"nova_orange_xl_v9.0_1701002_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"nova_reality_xl_clip_vit_l14_f16.ckpt","file":"nova_reality_xl_f16.ckpt","text_encoder":"nova_reality_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"nova_unreal_xl_clip_vit_l14_f16.ckpt","file":"nova_unreal_xl_f16.ckpt","text_encoder":"nova_unreal_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"one_for_all_pony_fantasy_dpovae_clip_vit_l14_f16.ckpt","file":"one_for_all_pony_fantasy_dpovae_f16.ckpt","text_encoder":"one_for_all_pony_fantasy_dpovae_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"oops_all_toons_illustrious_v1.0_clip_vit_l14_f16.ckpt","file":"oops_all_toons_illustrious_v1.0_f16.ckpt","text_encoder":"oops_all_toons_illustrious_v1.0_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"oops_all_vpred_noobai_western_2d_furry_toon_clip_vit_l14_f16.ckpt","file":"oops_all_vpred_noobai_western_2d_furry_toon_f16.ckpt","text_encoder":"oops_all_vpred_noobai_western_2d_furry_toon_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"vae_ft_mse_840000_f16.ckpt","file":"ootd_vton_full_body_1.0_f16.ckpt","text_encoder":"clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","autoencoder":"vae_ft_mse_840000_f16.ckpt","file":"ootd_vton_upper_body_1.0_f16.ckpt","text_encoder":"clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","file":"papercut_v1_f16.ckpt","text_encoder":"papercut_v1_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"photonic_fusion_sdxl_clip_vit_l14_f16.ckpt","file":"photonic_fusion_sdxl_f16.ckpt","text_encoder":"photonic_fusion_sdxl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"pikon_realism_v2_alt_clip_vit_l14_f16.ckpt","file":"pikon_realism_v2_alt_f16.ckpt","text_encoder":"pikon_realism_v2_alt_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"pikon_realism_v2_alt_clip_vit_l14_f16.ckpt","file":"pikon_realism_v2_alt_q6p_q8p.ckpt","text_encoder":"pikon_realism_v2_alt_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"sdxl_vae_v1.0_f16.ckpt","file":"pixart_sigma_xl_2_1024_ms_f16.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"pixart"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"sdxl_vae_v1.0_f16.ckpt","file":"pixart_sigma_xl_2_1024_ms_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"pixart"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"sdxl_vae_v1.0_f16.ckpt","file":"pixart_sigma_xl_2_512_ms_f16.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"pixart"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"sdxl_vae_v1.0_f16.ckpt","file":"pixart_sigma_xl_2_512_ms_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"pixart"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"pixelwave_10_clip_vit_l14_f16.ckpt","file":"pixelwave_10_f16.ckpt","text_encoder":"pixelwave_10_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"pixelwave_10_clip_vit_l14_f16.ckpt","file":"pixelwave_10_q6p_q8p.ckpt","text_encoder":"pixelwave_10_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"pixelwave_flux_1_schnell_04_q5p_svd.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"pixelwave_flux_1_schnell_04_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"pixelwave_v9_clip_vit_l14_f16.ckpt","file":"pixelwave_v9_f16.ckpt","text_encoder":"pixelwave_v9_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"pixelwave_v9_clip_vit_l14_f16.ckpt","file":"pixelwave_v9_q6p_q8p.ckpt","text_encoder":"pixelwave_v9_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"plant_milk_model_suite_flax_1331188_clip_vit_l14_f16.ckpt","file":"plant_milk_model_suite_flax_1331188_f16.ckpt","text_encoder":"plant_milk_model_suite_flax_1331188_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"plant_milk_model_suite_hemp_ii_1714314_clip_vit_l14_f16.ckpt","file":"plant_milk_model_suite_hemp_ii_1714314_f16.ckpt","text_encoder":"plant_milk_model_suite_hemp_ii_1714314_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"playground_v2.5_f16.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"playground_v2.5_q6p_q8p.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"playground_v2_f16.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"playground_v2_q6p_q8p.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"pony_realism_v2.1_534642_clip_vit_l14_f16.ckpt","file":"pony_realism_v2.1_534642_f16.ckpt","text_encoder":"pony_realism_v2.1_534642_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"pony_realism_v2.2_914390_clip_vit_l14_f16.ckpt","file":"pony_realism_v2.2_914390_f16.ckpt","text_encoder":"pony_realism_v2.2_914390_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"praeclarus_illustriousxl_clip_vit_l14_f16.ckpt","file":"praeclarus_illustriousxl_f16.ckpt","text_encoder":"praeclarus_illustriousxl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"prefect_illustrious_xl_v1.0_1379960_clip_vit_l14_f16.ckpt","file":"prefect_illustrious_xl_v1.0_1379960_f16.ckpt","text_encoder":"prefect_illustrious_xl_v1.0_1379960_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"prefect_illustrious_xl_v1.5_1731647_clip_vit_l14_f16.ckpt","file":"prefect_illustrious_xl_v1.5_1731647_f16.ckpt","text_encoder":"prefect_illustrious_xl_v1.5_1731647_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"prefect_pony_xl_clip_vit_l14_f16.ckpt","file":"prefect_pony_xl_f16.ckpt","text_encoder":"prefect_pony_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"proteus_v0.3_clip_vit_l14_f16.ckpt","file":"proteus_v0.3_f16.ckpt","text_encoder":"proteus_v0.3_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"proteus_v0.3_clip_vit_l14_f16.ckpt","file":"proteus_v0.3_q6p_q8p.ckpt","text_encoder":"proteus_v0.3_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","file":"qwen_image_1.0_bf16.ckpt","text_encoder":"qwen_2.5_vl_7b_f16.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","file":"qwen_image_1.0_bf16_q6p.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","file":"qwen_image_1.0_bf16_q8p.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","file":"qwen_image_1.0_f16.ckpt","text_encoder":"qwen_2.5_vl_7b_f16.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","file":"qwen_image_1.0_q6p.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","file":"qwen_image_1.0_q8p.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_2.1_vae_f16.ckpt","file":"qwen_image_2.1_f16.ckpt","text_encoder":"qwen_3_vl_8b_instruct_f16.ckpt","version":"qwen_image_2_1"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_2.1_vae_f16.ckpt","file":"qwen_image_2.1_i4x.ckpt","text_encoder":"qwen_3_vl_8b_instruct_i8x.ckpt","version":"qwen_image_2_1"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_2.1_vae_f16.ckpt","file":"qwen_image_2.1_i8x.ckpt","text_encoder":"qwen_3_vl_8b_instruct_i8x.ckpt","version":"qwen_image_2_1"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_2.1_vae_f16.ckpt","file":"qwen_image_2.1_q6p.ckpt","text_encoder":"qwen_3_vl_8b_instruct_i8x.ckpt","version":"qwen_image_2_1"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_2.1_vae_f16.ckpt","file":"qwen_image_2.1_q8p.ckpt","text_encoder":"qwen_3_vl_8b_instruct_i8x.ckpt","version":"qwen_image_2_1"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_2.1_vae_f16.ckpt","file":"qwen_image_2.1_turbo_f16.ckpt","text_encoder":"qwen_3_vl_8b_instruct_f16.ckpt","version":"qwen_image_2_1"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_2.1_vae_f16.ckpt","file":"qwen_image_2.1_turbo_i4x.ckpt","text_encoder":"qwen_3_vl_8b_instruct_i8x.ckpt","version":"qwen_image_2_1"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_2.1_vae_f16.ckpt","file":"qwen_image_2.1_turbo_i8x.ckpt","text_encoder":"qwen_3_vl_8b_instruct_i8x.ckpt","version":"qwen_image_2_1"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_2.1_vae_f16.ckpt","file":"qwen_image_2.1_turbo_q6p.ckpt","text_encoder":"qwen_3_vl_8b_instruct_i8x.ckpt","version":"qwen_image_2_1"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_2.1_vae_f16.ckpt","file":"qwen_image_2.1_turbo_q8p.ckpt","text_encoder":"qwen_3_vl_8b_instruct_i8x.ckpt","version":"qwen_image_2_1"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","file":"qwen_image_2512_bf16.ckpt","text_encoder":"qwen_2.5_vl_7b_f16.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","file":"qwen_image_2512_bf16_i8x.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","file":"qwen_image_2512_bf16_q6p.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","file":"qwen_image_2512_bf16_q8p.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","file":"qwen_image_2512_i8x.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","file":"qwen_image_2512_q6p.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","file":"qwen_image_2512_q8p.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"qwen_2.5_vl_7b_vit_f16.ckpt","file":"qwen_image_edit_1.0_q6p.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"qwen_2.5_vl_7b_vit_f16.ckpt","file":"qwen_image_edit_1.0_q8p.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"qwen_2.5_vl_7b_vit_f16.ckpt","file":"qwen_image_edit_2509_bf16.ckpt","text_encoder":"qwen_2.5_vl_7b_f16.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"qwen_2.5_vl_7b_vit_f16.ckpt","file":"qwen_image_edit_2509_bf16_q6p.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"qwen_2.5_vl_7b_vit_f16.ckpt","file":"qwen_image_edit_2509_bf16_q8p.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things curated models.json","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"qwen_2.5_vl_7b_vit_f16.ckpt","file":"qwen_image_edit_2509_f16.ckpt","text_encoder":"qwen_2.5_vl_7b_f16.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"qwen_2.5_vl_7b_vit_f16.ckpt","file":"qwen_image_edit_2509_q6p.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"qwen_2.5_vl_7b_vit_f16.ckpt","file":"qwen_image_edit_2509_q8p.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"qwen_2.5_vl_7b_vit_f16.ckpt","file":"qwen_image_edit_2511_bf16_i8x.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"qwen_2.5_vl_7b_vit_f16.ckpt","file":"qwen_image_edit_2511_bf16_q6p.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"qwen_2.5_vl_7b_vit_f16.ckpt","file":"qwen_image_edit_2511_bf16_q8p.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"qwen_2.5_vl_7b_vit_f16.ckpt","file":"qwen_image_edit_2511_i8x.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"qwen_2.5_vl_7b_vit_f16.ckpt","file":"qwen_image_edit_2511_q6p.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_vae_f16.ckpt","clip_encoder":"qwen_2.5_vl_7b_vit_f16.ckpt","file":"qwen_image_edit_2511_q8p.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_layered_vae_f16.ckpt","file":"qwen_image_layered_1.0_bf16_q6p.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"qwen_image_layered_vae_f16.ckpt","file":"qwen_image_layered_1.0_bf16_q8p.ckpt","text_encoder":"qwen_2.5_vl_7b_q8p.ckpt","version":"qwen_image"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"ratatoskr_animal__creature_and_furry__clip_vit_l14_f16.ckpt","file":"ratatoskr_animal__creature_and_furry__f16.ckpt","text_encoder":"ratatoskr_animal__creature_and_furry__open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"rayflux_v3.0_aio_q5p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"rayflux_v3.0_aio_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"realcartoon_xl_clip_vit_l14_f16.ckpt","file":"realcartoon_xl_f16.ckpt","text_encoder":"realcartoon_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"realism_by_stable_yogi_pony_v3_vae_992946_clip_vit_l14_f16.ckpt","file":"realism_by_stable_yogi_pony_v3_vae_992946_f16.ckpt","text_encoder":"realism_by_stable_yogi_pony_v3_vae_992946_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"realism_by_stable_yogi_v4.0_fp16_1422871_clip_vit_l14_f16.ckpt","file":"realism_by_stable_yogi_v4.0_fp16_1422871_f16.ckpt","text_encoder":"realism_by_stable_yogi_v4.0_fp16_1422871_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"realism_sdxl_by_stable_yogi_clip_vit_l14_f16.ckpt","file":"realism_sdxl_by_stable_yogi_f16.ckpt","text_encoder":"realism_sdxl_by_stable_yogi_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"realistic_blend_xl_clip_vit_l14_f16.ckpt","file":"realistic_blend_xl_f16.ckpt","text_encoder":"realistic_blend_xl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"realistic_vision_v5.1_f16.ckpt","text_encoder":"realistic_vision_v5.1_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","file":"realistic_vision_v5.1_q6p_q8p.ckpt","text_encoder":"realistic_vision_v5.1_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"realvisxl_v4.0_clip_vit_l14_f16.ckpt","file":"realvisxl_v4.0_f16.ckpt","text_encoder":"realvisxl_v4.0_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"realvisxl_v4.0_clip_vit_l14_f16.ckpt","file":"realvisxl_v4.0_q6p_q8p.ckpt","text_encoder":"realvisxl_v4.0_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"redcraft___cads_updated_may4_commercial___advertising_design_system_clip_vit_l14_f16.ckpt","file":"redcraft___cads_updated_may4_commercial___advertising_design_system_f16.ckpt","text_encoder":"redcraft___cads_updated_may4_commercial___advertising_design_system_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"redshift_768_v_f16.ckpt","text_encoder":"redshift_768_v_open_clip_vit_h14_f16.ckpt","version":"v2"},{"_origin":"Draw Things curated models.json","file":"redshift_v1_f16.ckpt","text_encoder":"redshift_v1_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","file":"rev_animated_v1.22_f16.ckpt","text_encoder":"rev_animated_v1.22_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","file":"rev_animated_v1.22_q6p_q8p.ckpt","text_encoder":"rev_animated_v1.22_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"richyrichmixixl_clip_vit_l14_f16.ckpt","file":"richyrichmixixl_f16.ckpt","text_encoder":"richyrichmixixl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"rillusm___realistic_il_clip_vit_l14_f16.ckpt","file":"rillusm___realistic_il_f16.ckpt","text_encoder":"rillusm___realistic_il_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"samdoesart_v3_f16.ckpt","text_encoder":"samdoesart_v3_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"schnellmode_v3.3_q5p_svd.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"schnellmode_v3.3_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"sd3_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"sd3_large_3.5_f16.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sd3_large"},{"_origin":"Draw Things curated models.json","autoencoder":"sd3_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"sd3_large_3.5_q6p.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sd3_large"},{"_origin":"Draw Things curated models.json","autoencoder":"sd3_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"sd3_large_3.5_q8p.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sd3_large"},{"_origin":"Draw Things curated models.json","autoencoder":"sd3_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"sd3_large_turbo_3.5_q6p.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sd3_large"},{"_origin":"Draw Things curated models.json","autoencoder":"sd3_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"sd3_large_turbo_3.5_q8p.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sd3_large"},{"_origin":"Draw Things curated models.json","autoencoder":"sd3_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"sd3_medium_3.5_f16.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sd3"},{"_origin":"Draw Things curated models.json","autoencoder":"sd3_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"sd3_medium_3.5_q8p.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sd3"},{"_origin":"Draw Things curated models.json","autoencoder":"sd3_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"sd3_medium_f16.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sd3"},{"_origin":"Draw Things curated models.json","autoencoder":"sd3_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"sd3_medium_q8p.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sd3"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","file":"sd_v1.4_f16.ckpt","version":"v1"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","file":"sd_v1.5_f16.ckpt","version":"v1"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","file":"sd_v1.5_inpainting_f16.ckpt","version":"v1"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","file":"sd_v2.0_768_v_f16.ckpt","text_encoder":"open_clip_vit_h14_f16.ckpt","version":"v2"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","file":"sd_v2.0_depth_f16.ckpt","text_encoder":"open_clip_vit_h14_f16.ckpt","version":"v2"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","file":"sd_v2.0_f16.ckpt","text_encoder":"open_clip_vit_h14_f16.ckpt","version":"v2"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","file":"sd_v2.0_inpainting_f16.ckpt","text_encoder":"open_clip_vit_h14_f16.ckpt","version":"v2"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","file":"sd_v2.1_768_v_f16.ckpt","text_encoder":"open_clip_vit_h14_f16.ckpt","version":"v2"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","file":"sd_v2.1_f16.ckpt","text_encoder":"open_clip_vit_h14_f16.ckpt","version":"v2"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"sdxl_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"sd_xl_base_0.9_f16.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sdxlbase"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"sd_xl_base_1.0_f16.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sdxlbase"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"sd_xl_base_1.0_q6p_q8p.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sdxlbase"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"sdxl_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"sd_xl_refiner_0.9_f16.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sdxlrefiner"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"sd_xl_refiner_1.0_f16.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sdxlrefiner"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"sd_xl_refiner_1.0_q6p_q8p.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sdxlrefiner"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"sd_xl_turbo_f16.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"sd_xl_turbo_q6p_q8p.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"seedvr2_vae_f16.ckpt","file":"seedvr2_3b_i8x.ckpt","text_encoder":"seedvr2_3b_i8x.ckpt","version":"seedvr2_3b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"seedvr2_vae_f16.ckpt","file":"seedvr2_3b_q6p.ckpt","text_encoder":"seedvr2_3b_q6p.ckpt","version":"seedvr2_3b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"seedvr2_vae_f16.ckpt","file":"seedvr2_3b_q8p.ckpt","text_encoder":"seedvr2_3b_q8p.ckpt","version":"seedvr2_3b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"seedvr2_vae_f16.ckpt","file":"seedvr2_7b_i8x.ckpt","text_encoder":"seedvr2_7b_i8x.ckpt","version":"seedvr2_7b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"seedvr2_vae_f16.ckpt","file":"seedvr2_7b_q6p.ckpt","text_encoder":"seedvr2_7b_q6p.ckpt","version":"seedvr2_7b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"seedvr2_vae_f16.ckpt","file":"seedvr2_7b_q8p.ckpt","text_encoder":"seedvr2_7b_q8p.ckpt","version":"seedvr2_7b"},{"_origin":"Draw Things curated models.json","file":"seek_art_mega_v1_f16.ckpt","text_encoder":"seek_art_mega_v1_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"shuttle_jaguar_q5p_svd.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"shuttle_jaguar_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"shuttle_v3.1_aesthetic_q5p_svd.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"shuttle_v3.1_aesthetic_q8p.ckpt","text_encoder":"t5_xxl_encoder_q6p.ckpt","version":"flux1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"silvermoonmix_illustrious_evolved_clip_vit_l14_f16.ckpt","file":"silvermoonmix_illustrious_evolved_f16.ckpt","text_encoder":"silvermoonmix_illustrious_evolved_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"singlo_illustrious_clip_vit_l14_f16.ckpt","file":"singlo_illustrious_f16.ckpt","text_encoder":"singlo_illustrious_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"skibidimix_clip_vit_l14_f16.ckpt","file":"skibidimix_f16.ckpt","text_encoder":"skibidimix_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"hunyuan_video_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"skyreels_v1_hunyuan_i2v_q5p_svd.ckpt","text_encoder":"llava_llama_3_8b_v1.1_q8p.ckpt","version":"hunyuan_video"},{"_origin":"Draw Things curated models.json","autoencoder":"hunyuan_video_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"skyreels_v1_hunyuan_i2v_q8p.ckpt","text_encoder":"llava_llama_3_8b_v1.1_q8p.ckpt","version":"hunyuan_video"},{"_origin":"Draw Things curated models.json","autoencoder":"hunyuan_video_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"skyreels_v1_hunyuan_t2v_q5p_svd.ckpt","text_encoder":"llava_llama_3_8b_v1.1_q8p.ckpt","version":"hunyuan_video"},{"_origin":"Draw Things curated models.json","autoencoder":"hunyuan_video_vae_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"skyreels_v1_hunyuan_t2v_q8p.ckpt","text_encoder":"llava_llama_3_8b_v1.1_q8p.ckpt","version":"hunyuan_video"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"skyreels_v2_i2v_1.3b_540p_f16.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_1_3b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"skyreels_v2_i2v_1.3b_540p_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_1_3b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"skyreels_v2_i2v_14b_540p_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"skyreels_v2_i2v_14b_540p_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"skyreels_v2_i2v_14b_720p_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"skyreels_v2_i2v_14b_720p_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"skyreels_v2_t2v_14b_540p_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"skyreels_v2_t2v_14b_540p_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"skyreels_v2_t2v_14b_720p_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"skyreels_v2_t2v_14b_720p_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"smooth_mix_noobai_illustrious_pony_illustrious_v.2_1401686_clip_vit_l14_f16.ckpt","file":"smooth_mix_noobai_illustrious_pony_illustrious_v.2_1401686_f16.ckpt","text_encoder":"smooth_mix_noobai_illustrious_pony_illustrious_v.2_1401686_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"smooth_mix_noobai_illustrious_pony_illustrious_v.3_1470541_clip_vit_l14_f16.ckpt","file":"smooth_mix_noobai_illustrious_pony_illustrious_v.3_1470541_f16.ckpt","text_encoder":"smooth_mix_noobai_illustrious_pony_illustrious_v.3_1470541_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"smooth_mix_noobai_illustrious_pony_noobai_v2.0_1629718_clip_vit_l14_f16.ckpt","file":"smooth_mix_noobai_illustrious_pony_noobai_v2.0_1629718_f16.ckpt","text_encoder":"smooth_mix_noobai_illustrious_pony_noobai_v2.0_1629718_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"smooth_mix_noobai_illustrious_pony_pony_v.3_997031_clip_vit_l14_f16.ckpt","file":"smooth_mix_noobai_illustrious_pony_pony_v.3_997031_f16.ckpt","text_encoder":"smooth_mix_noobai_illustrious_pony_pony_v.3_997031_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"smooth_mix_noobai_illustrious_pony_realism_1675843_clip_vit_l14_f16.ckpt","file":"smooth_mix_noobai_illustrious_pony_realism_1675843_f16.ckpt","text_encoder":"smooth_mix_noobai_illustrious_pony_realism_1675843_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"snowpony_clip_vit_l14_f16.ckpt","file":"snowpony_f16.ckpt","text_encoder":"snowpony_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"spiderverse_v1_f16.ckpt","text_encoder":"spiderverse_v1_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"ssd_1b_f16.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"ssd_1b"},{"_origin":"Draw Things curated models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"clip_vit_l14_f16.ckpt","file":"ssd_1b_q6p_q8p.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"ssd_1b"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"steinillustrious_clip_vit_l14_f16.ckpt","file":"steinillustrious_f16.ckpt","text_encoder":"steinillustrious_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"supermarionation_v2_f16.ckpt","text_encoder":"supermarionation_v2_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","clip_encoder":"svd_i2v_1.0_f16.ckpt","file":"svd_i2v_1.0_f16.ckpt","text_encoder":"open_clip_vit_h14_vision_model_f16.ckpt","version":"svd_i2v"},{"_origin":"Draw Things curated models.json","clip_encoder":"svd_i2v_1.0_q6p_q8p.ckpt","file":"svd_i2v_1.0_q6p_q8p.ckpt","text_encoder":"open_clip_vit_h14_vision_model_f16.ckpt","version":"svd_i2v"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","clip_encoder":"svd_i2v_xt_1.0_f16.ckpt","file":"svd_i2v_xt_1.0_f16.ckpt","text_encoder":"open_clip_vit_h14_vision_model_f16.ckpt","version":"svdi2v"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","clip_encoder":"svd_i2v_xt_1.0_q6p_q8p.ckpt","file":"svd_i2v_xt_1.0_q6p_q8p.ckpt","text_encoder":"open_clip_vit_h14_vision_model_f16.ckpt","version":"svdi2v"},{"_origin":"Draw Things curated models.json","clip_encoder":"svd_i2v_xt_1.1_f16.ckpt","file":"svd_i2v_xt_1.1_f16.ckpt","text_encoder":"open_clip_vit_h14_vision_model_f16.ckpt","version":"svd_i2v"},{"_origin":"Draw Things curated models.json","clip_encoder":"svd_i2v_xt_1.1_q6p_q8p.ckpt","file":"svd_i2v_xt_1.1_q6p_q8p.ckpt","text_encoder":"open_clip_vit_h14_vision_model_f16.ckpt","version":"svd_i2v"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"throwing_pasta_mix_spaghetti_clip_vit_l14_f16.ckpt","file":"throwing_pasta_mix_spaghetti_f16.ckpt","text_encoder":"throwing_pasta_mix_spaghetti_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"toonify_toonify_illustrious_1495132_clip_vit_l14_f16.ckpt","file":"toonify_toonify_illustrious_1495132_f16.ckpt","text_encoder":"toonify_toonify_illustrious_1495132_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"toonify_toonify_ponydiffusionxl_410539_clip_vit_l14_f16.ckpt","file":"toonify_toonify_ponydiffusionxl_410539_f16.ckpt","text_encoder":"toonify_toonify_ponydiffusionxl_410539_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"trnlgcy_f16.ckpt","text_encoder":"trnlgcy_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","file":"tt_animerge_f16.ckpt","text_encoder":"tt_animerge_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"ultra_realistic_by_stable_yogi_pony_clip_vit_l14_f16.ckpt","file":"ultra_realistic_by_stable_yogi_pony_f16.ckpt","text_encoder":"ultra_realistic_by_stable_yogi_pony_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"umbroxponyxl_clip_vit_l14_f16.ckpt","file":"umbroxponyxl_f16.ckpt","text_encoder":"umbroxponyxl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"uncanny_valley_clip_vit_l14_f16.ckpt","file":"uncanny_valley_f16.ckpt","text_encoder":"uncanny_valley_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"untitled_pony_clip_vit_l14_f16.ckpt","file":"untitled_pony_f16.ckpt","text_encoder":"untitled_pony_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"virtual_diffusion_pony_xl_2025_clip_vit_l14_f16.ckpt","file":"virtual_diffusion_pony_xl_2025_f16.ckpt","text_encoder":"virtual_diffusion_pony_xl_2025_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"vixon_s_dream_weave_clip_vit_l14_f16.ckpt","file":"vixons_dream_weave_f16.ckpt","text_encoder":"vixon_s_dream_weave_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","file":"voxelart_v1_f16.ckpt","text_encoder":"voxelart_v1_clip_vit_l14_f16.ckpt","version":"v1"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"wai_shuffle_noob_clip_vit_l14_f16.ckpt","file":"wai_shuffle_noob_f16.ckpt","text_encoder":"wai_shuffle_noob_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"wan_2.1_1.3b_fun_inp_f16.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_1_3b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"wan_2.1_1.3b_fun_inp_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_1_3b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"wan_2.1_1.3b_v1.1_fun_inp_f16.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_1_3b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"wan_2.1_1.3b_v1.1_fun_inp_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_1_3b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"wan_2.1_14b_fun_inp_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"wan_2.1_14b_fun_inp_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"wan_2.1_14b_i2v_fusionx_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"wan_2.1_14b_i2v_fusionx_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_2.1_14b_t2v_fusionx_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_2.1_14b_t2v_fusionx_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"wan_2.1_14b_v1.1_fun_inp_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"wan_2.1_14b_v1.1_fun_inp_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_v2.1_1.3b_480p_f16.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_1_3b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_v2.1_1.3b_480p_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_1_3b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_v2.1_14b_720p_q5p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_14b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_v2.1_14b_720p_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_14b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_v2.1_14b_720p_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_14b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"wan_v2.1_14b_i2v_480p_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_14b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"wan_v2.1_14b_i2v_480p_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_14b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"wan_v2.1_14b_i2v_720p_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_14b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","clip_encoder":"open_clip_xlm_roberta_large_vit_h14_f16.ckpt","file":"wan_v2.1_14b_i2v_720p_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_14b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.2_video_vae_f16.ckpt","file":"wan_v2.2_5b_ti2v_f16.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan22_5b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.2_video_vae_f16.ckpt","file":"wan_v2.2_5b_ti2v_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan22_5b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_v2.2_a14b_hne_i2v_i8x.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_14b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_v2.2_a14b_hne_i2v_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_14b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_v2.2_a14b_hne_i2v_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_14b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_v2.2_a14b_hne_t2v_i8x.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_v2.2_a14b_hne_t2v_lightning_250928_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things curated models.json","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_v2.2_a14b_hne_t2v_lightning_250928_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan_v2_1_14b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_v2.2_a14b_hne_t2v_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_14b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_v2.2_a14b_hne_t2v_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_14b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_v2.2_a14b_lne_i2v_i8x.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_14b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_v2.2_a14b_lne_i2v_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_14b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_v2.2_a14b_lne_i2v_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_14b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_v2.2_a14b_lne_t2v_i8x.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_14b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_v2.2_a14b_lne_t2v_q6p_svd.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_14b"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"wan_v2.1_video_vae_f16.ckpt","file":"wan_v2.2_a14b_lne_t2v_q8p.ckpt","text_encoder":"umt5_xxl_encoder_q8p.ckpt","version":"wan21_14b"},{"_origin":"Draw Things curated models.json","file":"wd_v1.3_f16.ckpt","version":"v1"},{"_origin":"Draw Things curated models.json","autoencoder":"wurstchen_3.0_stage_a_hq_f16.ckpt","file":"wurstchen_3.0_stage_c_f32_f16.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"wurstchen_v3_0_stage_c"},{"_origin":"Draw Things curated models.json","autoencoder":"wurstchen_3.0_stage_a_hq_f16.ckpt","file":"wurstchen_3.0_stage_c_f32_q6p_q8p.ckpt","text_encoder":"open_clip_vit_bigg14_f16.ckpt","version":"wurstchen_v3_0_stage_c"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","file":"z_image_1.0_f16.ckpt","text_encoder":"qwen_3_vl_4b_instruct_f16.ckpt","version":"z_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","file":"z_image_1.0_i8x.ckpt","text_encoder":"qwen_3_vl_4b_instruct_q8p.ckpt","version":"z_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","file":"z_image_1.0_q6p.ckpt","text_encoder":"qwen_3_vl_4b_instruct_q8p.ckpt","version":"z_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","file":"z_image_1.0_q8p.ckpt","text_encoder":"qwen_3_vl_4b_instruct_q8p.ckpt","version":"z_image"},{"_origin":"Draw Things curated models.json","autoencoder":"flux_1_vae_f16.ckpt","file":"z_image_turbo_1.0_f16.ckpt","text_encoder":"qwen_3_vl_4b_instruct_f16.ckpt","version":"z_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","file":"z_image_turbo_1.0_i8x.ckpt","text_encoder":"qwen_3_vl_4b_instruct_q8p.ckpt","version":"z_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","file":"z_image_turbo_1.0_q6p.ckpt","text_encoder":"qwen_3_vl_4b_instruct_q8p.ckpt","version":"z_image"},{"_origin":"Draw Things Swift ModelZoo.builtinSpecifications","autoencoder":"flux_1_vae_f16.ckpt","file":"z_image_turbo_1.0_q8p.ckpt","text_encoder":"qwen_3_vl_4b_instruct_q8p.ckpt","version":"z_image"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"zavychromaxl_clip_vit_l14_f16.ckpt","file":"zavychromaxl_f16.ckpt","text_encoder":"zavychromaxl_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"},{"_origin":"Draw Things official community uncurated_models.json","autoencoder":"sdxl_vae_v1.0_f16.ckpt","clip_encoder":"zep9_clip_vit_l14_f16.ckpt","file":"zep9_f16.ckpt","text_encoder":"zep9_open_clip_vit_bigg14_f16.ckpt","version":"sdxl_base_v0.9"}]'''
_CT_DT_CATALOG_CONFLICTS = {}

_CT_CATALOG_LOADED = False


def _ct_load_embedded_catalog():
    """Lazily parse the embedded catalog on first model lookup and drop the raw JSON."""
    global _CT_CATALOG_LOADED, _CT_DT_CATALOG_ROWS_JSON
    if _CT_CATALOG_LOADED:
        return
    _CT_CATALOG_LOADED = True
    raw = _CT_DT_CATALOG_ROWS_JSON
    if raw is None:
        return
    _CT_DT_CATALOG_ROWS_JSON = None
    for item in json.loads(raw):
        filename = item.get('file')
        version = item.get('version')
        if not isinstance(filename, str) or not filename.lower().endswith('.ckpt') or not isinstance(version, str):
            continue
        key = filename.casefold()
        previous = DT_BUILTIN_EXACT.get(key)
        if previous is not None:
            if _ct_version_identity(previous['version']) != _ct_version_identity(version):
                _CT_DT_CATALOG_CONFLICTS[key] = (previous['version'], version)
            continue
        DT_BUILTIN_EXACT[key] = item


def _ct_version_identity(value):
    value = str(value).casefold().replace('.', '_').replace('-', '_')
    aliases = {
        'sdxlbasev0_9': 'sdxl', 'sdxl_base_v0_9': 'sdxl', 'sdxlbase': 'sdxl',
        'qwenimage': 'qwen_image', 'zimage': 'z_image', 'flux_1': 'flux1',
        'flux2_4b': 'flux2_4b', 'flux2klein4b': 'flux2_4b', 'ltx2_3': 'ltx2_3',
        'wan_v2_1_14b': 'wan21_14b', 'wan_v2_1_1_3b': 'wan21_1_3b',
        'hidream_i1': 'hidreami1', 'svd_i2v': 'svdi2v', 'ernie_image': 'ernieimage',
    }
    return aliases.get(value, value)


ARCH = {
    'sdxlbase': 'sdxl', 'sdxl_base_v0.9': 'sdxl',
    'z_image': 'z_image', 'qwen_image': 'qwen_image',
    'flux1': 'flux1', 'flux2_4b': 'flux2_4b',
}

class ModelResolutionError(ValueError): pass


# Resolution is per distinct historical filename. Only filename-derived
# search strings leave the machine; no image/prompt/DB contents are transmitted.
from urllib.error import HTTPError as _CT_HTTPError, URLError as _CT_URLError
from urllib.parse import urlencode as _ct_urlencode
from urllib.request import Request as _CT_Request, urlopen as _ct_urlopen

_CT_CIVITAI_API = 'https://civitai.com/api/v1/models'
_CT_CIVITAI_TIMEOUT = 7
_CT_CIVITAI_MAX_REPLY = 8_000_000
_CT_CIVITAI_GENERIC = frozenset({'model','checkpoint','diffusion','diffusionpytorchmodel',
    'pytorchmodel','modelweights','weights','unet','transformer','final','latest','ema','fp16','bf16'})
_CT_CIVITAI_PRECISION = frozenset({'f16','f32','bf16','f8','i8x','i4x','q8p','q6p',
    'q4p','q5p','q8','int8','fp16','fp32'})
_CT_CIVITAI_EXTS = ('.safetensors','.ckpt','.pt','.pth','.bin','.gguf')


def _ct_civitai_stem(filename):
    name=str(filename).replace('\\','/').rsplit('/',1)[-1]
    for ext in _CT_CIVITAI_EXTS:
        if name.casefold().endswith(ext):
            return name[:-len(ext)]
    return name


def _ct_civitai_compact(value):
    return re.sub('[^a-z0-9]','',str(value).casefold())


def _ct_civitai_source_stem(filename):
    base=_ct_civitai_stem(filename)
    parts=re.split('[_ .-]',base)
    if len(parts)>1 and parts[-1].casefold() in _CT_CIVITAI_PRECISION:
        base=base[:-(len(parts[-1])+1)]
    return base


def _ct_civitai_file_equal(dt_name, original_file):
    requested=_ct_civitai_compact(_ct_civitai_source_stem(dt_name))
    full=_ct_civitai_compact(_ct_civitai_stem(dt_name))
    if len(requested)<7 or requested in _CT_CIVITAI_GENERIC:
        return False
    target=_ct_civitai_compact(_ct_civitai_stem(original_file))
    return bool(target and target in (requested,full))


def _ct_civitai_queries(filename):
    """Discover Civitai *model titles*, not nonexistent DT .ckpt source files."""
    base = _ct_civitai_source_stem(filename)
    base_no_ver = _CT_VERSION_SUFFIX_RE.sub('', base).strip()
    spaced = re.sub(r'(?<=[a-z])(?=[A-Z])', ' ', base)
    spaced = _CT_SPACED_RE.sub(' ', spaced).strip()
    without_version = _CT_SPACED_RE.sub(' ', re.sub(r'(?<=[a-z])(?=[A-Z])', ' ', base_no_ver)).strip()
    descriptor_removed = re.sub(r'(?i)nsfw', ' ', without_version)
    descriptor_removed = re.sub(r'\s+', ' ', descriptor_removed).strip()
    choices = [spaced, without_version, descriptor_removed, base]
    if not without_version and spaced:
        choices.append(spaced.split(' ')[0])
    return list(dict.fromkeys(q for q in choices if len(_ct_civitai_compact(q)) >= 5))[:6]


def _ct_civitai_descriptive_root(value):
    """Ignore common descriptive title qualifiers ONLY with version/file proof.

    This must NOT be used to identify a family on its own. These labels can
    differ between the original DT-imported filename, Civitai model TITLE,
    and the actual published version FILE while still referring to the same
    named release; see WAI-NSFW-illustrious v8.0.
    """
    return re.sub(r'(?:nsfw|sdxl)', '', _ct_civitai_compact(value))


def _ct_civitai_correlated_version(dt_filename, model_title, version_name, file_name):
    """Strong model-title + exact version-token + published FILE corroboration.

    Evidence need not have an *identical* original .safetensors name: Draw
    Things may have a shorter imported name, and Civitai filenames sometimes
    contain publication/asset numbers. Never infer from just a similar TITLE,
    substring, version number, or shared model family.
    """
    dt=_ct_civitai_compact(_ct_civitai_source_stem(dt_filename))
    tag=_ct_civitai_compact(version_name)
    if len(tag)<3 or not dt.endswith(tag):return False
    dt_root=dt[:-len(tag)]
    title=_ct_civitai_compact(model_title)
    file_stem=_ct_civitai_stem(file_name)
    # A third-party registry may publish a different filename for a model version.
    # Trim only an unmistakable separate *long numeric* asset suffix.
    file_stem=re.sub(r'[_\-.]\d{5,}$','',file_stem)
    file_compact=_ct_civitai_compact(file_stem)
    cleaned_dt=_ct_civitai_descriptive_root(dt_root)
    cleaned_title=_ct_civitai_descriptive_root(title)
    cleaned_file=_ct_civitai_descriptive_root(file_compact)
    if len(cleaned_dt)<7 or cleaned_dt in _CT_CIVITAI_GENERIC:return False
    # Version must be present in both DT name AND the published source file.
    if not cleaned_file.endswith(tag):return False
    if cleaned_file[:-len(tag)]!=cleaned_dt:return False
    if cleaned_title!=cleaned_dt:return False
    # For descriptor-adjusted identities, demand a long distinctive root;
    # shorter common family names could collide despite a matching version.
    if (dt_root!=title or dt!=file_compact) and len(cleaned_dt)<9:
        # Exact title remains sufficient if FILE merely has a long numeric ID.
        if dt_root!=title:return False
    return True


# Civitai matched-model/version/file corroboration

def _ct_civitai_family(base):
    """Known Civitai *version-level* baseModel labels, never DT filenames."""
    s=re.sub(r'[\s_.-]+',' ',str(base).casefold()).strip()
    if re.match(r'^z ?image(?:turbo|base| |$)',s): return 'z_image','Z-Image'
    if re.match(r'^flux ?1(?: |$)',s): return 'flux1','FLUX.1'
    if re.match(r'^flux ?2(?: |$)',s):
        if 'klein' in s and re.search(r'\b4b\b',s): return 'flux2_4b','FLUX.2 Klein 4B'
        return 'flux2','FLUX.2'
    if re.match(r'^qwen ?image(?: |$)',s): return 'qwen_image','Qwen Image'
    if s=='illustrious' or s.startswith('illustrious '): return 'sdxl_base_v0.9','SDXL (Illustrious)'
    if s=='pony' or s.startswith('pony '): return 'sdxl_base_v0.9','SDXL (Pony)'
    if s=='noobai' or s.startswith('noobai '): return 'sdxl_base_v0.9','SDXL (NoobAI)'
    if re.match(r'^sdxl(?: |$)',s): return 'sdxl_base_v0.9','SDXL'
    if re.match(r'^sd 1(?: |$)',s): return 'sd_1','Stable Diffusion 1.x'
    if re.match(r'^sd 2(?: |$)',s): return 'sd_2','Stable Diffusion 2.x'
    if re.match(r'^sd ?3(?: |$)',s): return 'sd_3','Stable Diffusion 3'
    if re.match(r'^ltx(?: |$|2)',s): return 'ltx','LTX video'
    return None, str(base)


@_ct_functools.lru_cache(maxsize=1)
def _ct_civitai_ssl_context():
    """Use validated root CAs cached once per process."""
    if _ct_os.environ.get('SSL_CERT_FILE'):
        return _ct_ssl.create_default_context()
    try:
        import certifi
    except ImportError:
        return _ct_ssl.create_default_context()
    return _ct_ssl.create_default_context(cafile=certifi.where())


_CT_CIVITAI_TLS_LOCAL = _ct_threading.local()


def _ct_civitai_request(url):
    """Civitai HTTPS JSON client with cached SSLContext and keep-alive connection."""
    prefix = 'https://civitai.com'
    if not url.startswith(prefix):
        request = _CT_Request(url, headers={
            'Accept': 'application/json',
            'User-Agent': 'ComfyThings-' + CT_VERSION + ' (Draw Things history metadata conversion)',
        })
        with _ct_urlopen(request, timeout=_CT_CIVITAI_TIMEOUT,
                         context=_ct_civitai_ssl_context()) as response:
            if 'json' not in response.headers.get('Content-Type', '').casefold():
                raise ValueError('response content is not JSON')
            blob = response.read(_CT_CIVITAI_MAX_REPLY + 1)
    else:
        path = url[len(prefix):]
        headers = {
            'Accept': 'application/json',
            'User-Agent': 'ComfyThings-' + CT_VERSION + ' (Draw Things history metadata conversion)',
            'Connection': 'keep-alive',
        }
        blob = None
        for attempt in range(2):
            conn = getattr(_CT_CIVITAI_TLS_LOCAL, 'conn', None)
            if conn is None:
                conn = _ct_http_client.HTTPSConnection(
                    'civitai.com', 443,
                    timeout=_CT_CIVITAI_TIMEOUT,
                    context=_ct_civitai_ssl_context())
                _CT_CIVITAI_TLS_LOCAL.conn = conn
            try:
                conn.request('GET', path, headers=headers)
                response = conn.getresponse()
                status = response.status
                ctype = response.getheader('Content-Type') or ''
                data = response.read(_CT_CIVITAI_MAX_REPLY + 1)
                if status >= 400:
                    raise _CT_HTTPError(url, status, response.reason, response.headers, None)
                if 'json' not in ctype.casefold():
                    raise ValueError('response content is not JSON')
                blob = data
                break
            except (_ct_http_client.RemoteDisconnected, _ct_http_client.BadStatusLine, ConnectionResetError, BrokenPipeError):
                try:
                    conn.close()
                except Exception:
                    pass
                _CT_CIVITAI_TLS_LOCAL.conn = None
                if attempt == 1:
                    raise
            except _CT_HTTPError:
                raise
            except Exception:
                try:
                    conn.close()
                except Exception:
                    pass
                _CT_CIVITAI_TLS_LOCAL.conn = None
                raise
    if blob is None or len(blob) > _CT_CIVITAI_MAX_REPLY:
        raise ValueError('Civitai response exceeds safety limit')
    payload = json.loads(blob)
    if not isinstance(payload, dict):
        raise ValueError('unrecognized Civitai JSON structure')
    if re.fullmatch(r'https://civitai\.com/api/v1/models/\d+', url):
        if not isinstance(payload.get('modelVersions'), list):
            raise ValueError('unrecognized Civitai model detail response')
    elif not isinstance(payload.get('items'), list):
        raise ValueError('unrecognized Civitai model search response')
    return payload


# Civitai model-detail version coverage

def _ct_civitai_candidate_title(filename, title):
    """Only fetch details for the same distinctive model title/brand.

    Title alone is NEVER accepted as classification evidence. Even after
    fetching details, matching demands version + published source file.
    """
    stem=_ct_civitai_source_stem(filename)
    m=re.search(r'[_ .-](?:v\d+(?:\.\d+)*|[a-z]{1,8}\d{1,3})$',stem,flags=re.I)
    if not m:return False
    dt_root=_ct_civitai_descriptive_root(stem[:m.start()])
    brand=_ct_civitai_descriptive_root(title)
    return len(dt_root)>=7 and dt_root not in _CT_CIVITAI_GENERIC and dt_root==brand


def _ct_civitai_lookup(filename, *, get=None, max_pages=2):
    """Civitai title discovery -> full model versions -> exact/corroborated match.

    Civitai search may expose only a subset of a model's older versions.
    Fetch /api/v1/models/{id} for a distinctively matching *model title*
    before deciding that a version is absent. Never confirm by title alone.
    """
    if get is None:get=_ct_civitai_request
    seen=set();matches=[];failures=[];truncated=False;calls=0
    candidate_ids=set()
    MAX_DETAILS=8

    def inspect_model(item):
        if not isinstance(item,dict) or item.get('type') not in ('Checkpoint',None):return
        for version in item.get('modelVersions') or []:
            if not isinstance(version,dict):continue
            base=version.get('baseModel')
            if not isinstance(base,str) or not base.strip():continue
            for f in version.get('files') or []:
                if not isinstance(f,dict):continue
                name=f.get('name')
                if not isinstance(name,str):continue
                is_exact=_ct_civitai_file_equal(filename,name)
                is_correlated=_ct_civitai_correlated_version(
                    filename,item.get('name',''),version.get('name',''),name)
                if not (is_exact or is_correlated):continue
                identity=(item.get('id'),version.get('id'),name)
                if identity in seen:continue
                seen.add(identity)
                matches.append({'model_id':item.get('id'),
                    'version_id':version.get('id'),'file':name,'base':base,
                    'title':item.get('name',''),'version':version.get('name',''),
                    'evidence':'Exact normalized published version file' if is_exact
                               else 'Corroborated Civitai model title + version + file'})

    for query in _ct_civitai_queries(filename):
        cursor=None
        for page in range(max_pages):
            params={'query':query,'types':'Checkpoint','nsfw':'true',
                    'primaryFileOnly':'false','limit':'50'}
            if cursor:params['cursor']=cursor
            url=_CT_CIVITAI_API+'?'+_ct_urlencode(params)
            calls+=1
            try:
                response=get(url)
                if not isinstance(response,dict) or not isinstance(response.get('items'),list):
                    raise ValueError('unrecognized Civitai search JSON')
            except _CT_HTTPError as err:
                failures.append('HTTP %s'%err.code)
                if err.code in (401,403,429):
                    return {'status':'error','reason':'; '.join(failures),
                            'calls':calls,'matches':matches,'fatal_http':err.code}
                break
            except (_ct_http_client.HTTPException,TimeoutError,_CT_URLError,OSError,ValueError,TypeError,KeyError) as err:
                failures.append(type(err).__name__+': '+str(err)[:120])
                return {'status':'ambiguous' if matches else 'error',
                        'reason':'; '.join(failures),'calls':calls,'matches':matches}
            for item in response['items']:
                if not isinstance(item,dict) or item.get('type')!='Checkpoint':continue
                inspect_model(item)
                if _ct_civitai_candidate_title(filename,item.get('name','')):
                    mid=item.get('id')
                    if isinstance(mid,int) and not isinstance(mid,bool) and mid>0:
                        candidate_ids.add(mid)
            # Short-circuit once an unambiguous exact file match is found.
            if any(m['evidence'] == 'Exact normalized published version file' for m in matches):
                fams = {_ct_civitai_family(m['base'])[0] or 'unmapped:' + m['base'].casefold() for m in matches}
                if len(fams) == 1:
                    break
            metadata=response.get('metadata') or {}
            next_cursor=metadata.get('nextCursor')
            if not next_cursor or next_cursor==cursor:break
            if page+1>=max_pages:
                truncated=True;break
            cursor=next_cursor
        if any(m['evidence'] == 'Exact normalized published version file' for m in matches):
            fams = {_ct_civitai_family(m['base'])[0] or 'unmapped:' + m['base'].casefold() for m in matches}
            if len(fams) == 1:
                break

    if failures:
        return {'status':'ambiguous' if matches else 'error',
                'reason':'API problem: '+'; '.join(failures),
                'calls':calls,'matches':matches}
    if truncated and not matches:
        return {'status':'unknown',
                'reason':'search incomplete (truncated without exact match)',
                'calls':calls,'matches':matches}
    if not matches and len(candidate_ids)>MAX_DETAILS:
        return {'status':'ambiguous','reason':'Too many possible model-title matches to verify safely',
                'calls':calls,'matches':matches}

    # Fetch full version catalogs only when list discovery didn't already confirm an exact match.
    if not matches:
        for mid in sorted(candidate_ids):
            calls+=1
            try:
                detail=get(_CT_CIVITAI_API+'/'+str(mid))
                if (not isinstance(detail,dict) or detail.get('id')!=mid or
                    not isinstance(detail.get('modelVersions'),list) or
                    detail.get('type') not in (None,'Checkpoint')):
                    raise ValueError('unrecognized Civitai model detail for ID %s'%mid)
                inspect_model(detail)
            except _CT_HTTPError as err:
                failures.append('Model %s HTTP %s'%(mid,err.code))
                if err.code in (401,403,429):
                    break
            except (_ct_http_client.HTTPException,TimeoutError,_CT_URLError,OSError,ValueError,TypeError,KeyError) as err:
                failures.append('Model %s %s: %s'%(mid,type(err).__name__,str(err)[:100]))
                break
    if failures:
        return {'status':'ambiguous' if matches else 'error',
                'reason':'Civitai model details could not be fully checked: '+'; '.join(failures),
                'calls':calls,'matches':matches}
    if not matches:
        return {'status':'unknown','reason':'No confidently corroborated Civitai version/file match',
                'calls':calls,'matches':[]}
    families={_ct_civitai_family(m['base'])[0] or 'unmapped:'+m['base'].casefold() for m in matches}
    if len(families)>1:
        return {'status':'ambiguous','reason':'Matched Civitai versions disagree on baseModel',
                'calls':calls,'matches':matches}
    first=matches[0]
    evidence=' + '.join(dict.fromkeys(m['evidence'] for m in matches))
    return {'status':'confirmed','reason':evidence,'calls':calls,'matches':matches,
            'base':first['base'],'version':_ct_civitai_family(first['base'])[0],
            'label':_ct_civitai_family(first['base'])[1]}


def _ct_civitai_graph_spec(version, base):
    """Architecture references below are *known reference DT model dependencies*,
    NOT asserted original dependencies of the converted checkpoint. Never
    substitute the original model itself; all loader filenames remain preserved.
    """
    specs={
      'sdxl_base_v0.9':{},
      'z_image':{'text_encoder':'qwen_3_vl_4b_instruct_q8p.ckpt',
                 'autoencoder':'flux_1_vae_f16.ckpt'},
      'qwen_image':{'text_encoder':'qwen_2.5_vl_7b_q8p.ckpt',
                    'autoencoder':'qwen_image_vae_f16.ckpt'},
      'flux1':{'text_encoder':'t5_xxl_encoder_q6p.ckpt',
               'clip_encoder':'clip_vit_l14_f16.ckpt','autoencoder':'flux_1_vae_f16.ckpt'},
      'flux2_4b':{'text_encoder':'qwen_3_4b_q8p.ckpt',
                  'autoencoder':'flux_2_vae_f16.ckpt'},
    }
    fields=dict(specs.get(version,{}))
    fields['version']=version
    fields['_origin']='Civitai version file + baseModel; architecture support template'
    if version in specs:
        fields['_reference_dependencies'] = bool(fields.get('text_encoder'))
    return fields


def _ct_civitai_cache_path():
    if _ct_sys.platform == 'darwin':
        return _ct_Path.home() / 'Library' / 'Caches' / 'ComfyThings' / 'civitai_cache.json'
    base = _ct_os.environ.get('XDG_CACHE_HOME')
    if base:
        return _ct_Path(base) / 'ComfyThings' / 'civitai_cache.json'
    return _ct_Path.home() / '.cache' / 'ComfyThings' / 'civitai_cache.json'


class _CTModelResolver:
    """Run-lifetime + optional disk cache with offline/429 circuit breaker."""
    def __init__(self, get=None, *, offline=False, use_disk_cache=True):
        self.cache = {}
        self.get = get
        self.offline = bool(offline)
        self._lock = _ct_threading.Lock()
        self._circuit_open = False
        self._circuit_reason = ''
        self._consecutive_errors = 0
        self._disk_dirty = False
        self._disk_path = _ct_civitai_cache_path() if (use_disk_cache and not offline and get is None) else None
        if self._disk_path is not None and self._disk_path.is_file():
            try:
                loaded = json.loads(self._disk_path.read_text(encoding='utf-8'))
                if isinstance(loaded, dict):
                    for k, v in loaded.items():
                        if isinstance(k, str) and isinstance(v, dict) and v.get('status') == 'confirmed':
                            self.cache[k] = v
            except (OSError, ValueError, TypeError):
                pass

    def save_cache(self):
        if self._disk_path is None or not self._disk_dirty:
            return
        try:
            self._disk_path.parent.mkdir(parents=True, exist_ok=True)
            confirmed = {k: v for k, v in self.cache.items()
                         if v.get('status') == 'confirmed' and v.get('source') == 'Civitai'}
            fd, tmp = _ct_tempfile.mkstemp(prefix='.civitai-', suffix='.tmp', dir=str(self._disk_path.parent))
            try:
                with _ct_os.fdopen(fd, 'w', encoding='utf-8') as f:
                    json.dump(confirmed, f, ensure_ascii=True, separators=(',', ':'))
                _ct_os.replace(tmp, self._disk_path)
                self._disk_dirty = False
            except BaseException:
                try:
                    _ct_os.unlink(tmp)
                except OSError:
                    pass
                raise
        except OSError:
            pass

    def pre_resolve(self, filenames, max_workers=4):
        """Concurrently resolve distinct unknown basenames before export."""
        if self.offline:
            return
        pending = []
        seen = set()
        for fn in filenames:
            basename = Path(str(fn).replace('\\', '/')).name
            if not basename:
                continue
            key = basename.casefold()
            if key in seen or key in self.cache:
                continue
            seen.add(key)
            spec, _ = model_spec(basename)
            if spec is not None or key in _CT_DT_CATALOG_CONFLICTS:
                continue
            pending.append(basename)
        if len(pending) <= 1:
            for bn in pending:
                self.resolve(bn)
            return
        with _CT_ThreadPoolExecutor(max_workers=min(max_workers, len(pending))) as pool:
            list(pool.map(self.resolve, pending))

    def resolve(self, filename):
        basename = Path(str(filename).replace('\\', '/')).name
        key = basename.casefold()
        with self._lock:
            if key in self.cache:
                return self.cache[key]
        spec, origin = model_spec(basename)
        if spec is not None:
            label = _ct_dt_display_family(spec['version'])
            result = {'status': 'confirmed', 'source': 'Draw Things official catalog',
                      'source_description': origin, 'family_label': label,
                      'spec': spec, 'reason': 'Exact registered native Draw Things filename'}
        elif not basename:
            result = {'status': 'unknown', 'source': 'None',
                      'family_label': 'Unknown (could not identify definitively)',
                      'spec': None, 'reason': 'No checkpoint name in historical generation'}
        elif key in _CT_DT_CATALOG_CONFLICTS:
            result = {'status': 'ambiguous', 'source': 'Draw Things official catalog conflict',
                      'family_label': 'Unknown (could not identify definitively)',
                      'spec': None, 'reason': 'Conflicting official exact family records (no Civitai override)'}
        elif self.offline:
            result = {'status': 'unknown', 'source': 'Offline mode',
                      'family_label': 'Unknown (offline mode; Civitai lookup skipped)',
                      'spec': None, 'reason': 'Civitai lookup disabled (--offline or --dry-run)'}
        else:
            with self._lock:
                open_circuit = self._circuit_open
                circuit_reason = self._circuit_reason
            if open_circuit:
                result = {'status': 'error', 'source': 'Civitai lookup',
                          'family_label': 'Unknown (could not identify definitively)',
                          'spec': None, 'reason': 'Civitai lookup skipped (circuit breaker): ' + circuit_reason}
            else:
                lookup = _ct_civitai_lookup(basename, get=self.get)
                if lookup['status'] == 'error':
                    with self._lock:
                        self._consecutive_errors += 1
                        if lookup.get('fatal_http') in (401, 403, 429) or self._consecutive_errors >= 2:
                            self._circuit_open = True
                            self._circuit_reason = lookup.get('reason', 'network error')
                else:
                    with self._lock:
                        self._consecutive_errors = 0
                if lookup['status'] == 'confirmed' and lookup.get('version'):
                    spec = _ct_civitai_graph_spec(lookup['version'], lookup['base'])
                    refs = lookup['matches']
                    first = refs[0]
                    source = ('Civitai online model/version/file evidence: model %s version %s; '
                              'baseModel=%s; original published file=%s' % (
                                  first['model_id'], first['version_id'], lookup['base'], first['file']))
                    result = {'status': 'confirmed', 'source': 'Civitai', 'source_description': source,
                              'family_label': lookup['label'], 'spec': spec, 'reason': source}
                    self._disk_dirty = True
                elif lookup['status'] == 'confirmed':
                    result = {'status': 'confirmed', 'source': 'Civitai', 'source_description':
                              'Civitai exact published version file; unrecognized baseModel=' + lookup['base'],
                              'family_label': lookup['base'], 'spec': {'version': 'unmapped:' + lookup['base']},
                              'reason': 'Civitai version baseModel not mapped to ComfyUI graph'}
                    self._disk_dirty = True
                else:
                    result = {'status': lookup['status'], 'source': 'Civitai lookup',
                              'family_label': 'Unknown (could not identify definitively)',
                              'spec': None, 'reason': lookup['reason']}
        with self._lock:
            self.cache[key] = result
        return result


def _ct_dt_display_family(version):
    v=str(version)
    names={'v1':'Stable Diffusion 1.x','v2':'Stable Diffusion 2.x',
           'sdxlbase':'SDXL','sdxlrefiner':'SDXL Refiner',
           'sdxl_base_v0.9':'SDXL','sd3':'Stable Diffusion 3',
           'sd3_large':'Stable Diffusion 3 Large',
           'z_image':'Z-Image','qwen_image':'Qwen Image',
           'flux1':'FLUX.1','flux2_4b':'FLUX.2 Klein 4B',
           'flux2_9b':'FLUX.2 Klein 9B','ltx2':'LTX-2','ltx2_3':'LTX-2.3',
           'wan21_14b':'Wan 2.1 14B','wan_v2_1_14b':'Wan 2.1 14B',
           'wan21_1_3b':'Wan 2.1 1.3B','wan_v2_1_1_3b':'Wan 2.1 1.3B'}
    return names.get(v,v.replace('_',' '))


def _ct_add_family_to_note(workflow, meta, resolution):
    """Leftmost consolidated Note contains the exact model and provenance."""
    original=str(meta.get('model') or '(not recorded)')
    family=resolution['family_label']
    label='confirmed' if resolution['status']=='confirmed' else resolution['status']
    header=('Original Draw Things model filename: '+original+'\n'
            'Model family: '+family+'\n'
            'Identification: '+label+' — '+resolution['source']+'\n'
            'Identification details: '+resolution['reason']+'\n'
            'Family identification is separate from whether this ComfyUI graph supports its architecture.\n'
            'Please review all reconstructed nodes/settings and select compatible installed files.\n')
    if resolution.get('spec',{}):
        if resolution['spec'].get('_reference_dependencies'):
            header+=('Compatible architecture reference encoders/VAE are template examples, '
                     'not verified historical filenames or evidence that they are installed.\n')
    first=next((n for n in workflow['nodes'] if n['type']=='Note'),None)
    if first is None:
        g=Graph()
        g.note('Model identification',header,[0,0])
        note=g.nodes[0]
        note['id']=max([n['id'] for n in workflow['nodes']],default=0)+1
        note['order']=max([n['order'] for n in workflow['nodes']],default=-1)+1
        workflow['nodes'].append(note)
        workflow['last_node_id']=note['id']
    else:
        first['widgets_values']=[header+'\n'+str(first.get('widgets_values',[''])[0])]

def model_spec(file, resolved=None):
    """Use confirmed exact DT specification first, then supplied Civitai resolution."""
    _ct_load_embedded_catalog()
    key = Path(str(file).replace('\\','/')).name.casefold()
    if key in _CT_DT_CATALOG_CONFLICTS:
        return None, 'Conflicting official DT family specifications for exact name'
    entry = DT_BUILTIN_EXACT.get(key)
    if entry is not None:
        return entry, entry['_origin']
    if resolved is not None and resolved.get('source') == 'Civitai' and resolved.get('spec'):
        return resolved['spec'], resolved['source_description']
    return None, (resolved.get('reason') if resolved else
                  'No embedded exact DT family and Civitai lookup not supplied')

def generation_class(data):
    v = data.get('v2')
    if v is not None and not isinstance(v, dict):
        return 'unparseable_generation_config'
    v = v if isinstance(v, dict) else {}
    if v.get('hiresFix') or data.get('hires_fix'):
        return 'hires_fix_needs_verified_stages'
    if data.get('upscaler') or v.get('upscaler'):
        return 'upscaler_requires_source_processing_graph'
    raw_strength = data.get('strength')
    if raw_strength is not None and not isinstance(raw_strength, bool):
        try:
            s_val = float(raw_strength)
            if math.isfinite(s_val) and s_val < 1:
                return 'image_to_image_source_not_embedded'
        except (TypeError, ValueError):
            pass
    if v.get('controls'):
        return 'control_source_images_not_embedded'
    if v.get('refinerModel'):
        return 'refiner_requires_separate_stage'
    if v.get('tiledDiffusion'):
        return 'tiled_diffusion_not_reconstructed'
    return 'basic_text_to_image'


def _float(value,what,ct,lo=-1000,hi=1000):
    return ct._as_float(value,what,lo,hi)


def _common(d,ct):
    v = d.get('v2') if isinstance(d.get('v2'), dict) else {}
    m=re.fullmatch(r'(\d+)x(\d+)',str(d.get('size','')))
    if not m:raise ModelResolutionError('missing or invalid original image dimensions')
    w,h=map(int,m.groups())
    if min(w,h)<16 or max(w,h)>16384:raise ModelResolutionError('invalid dimensions')
    seed=ct._as_int(d.get('seed'),'seed',0,2**64-1)
    steps=ct._as_int(d.get('steps'),'steps',1,10000)
    cfg=_float(d.get('scale'),'CFG',ct,0,1000)
    warnings=[]
    try:
        sampler,scheduler=ct.sampler_mapping(d.get('sampler',''),warnings)
    except (ConversionError, ValueError, TypeError) as exc:
        # The sampler's exact algorithm may be unavailable in stock ComfyUI.
        # Give users a connected edit-ready graph with a disclosed provisional
        # selection rather than dropping the entire generation pipeline.
        sampler,scheduler='euler','normal'
        warnings.append('Original sampler %r has no established vanilla ComfyUI equivalent; provisional Euler/normal selected. Review before running. (%s)' % (d.get('sampler'),exc))
    batch=ct._as_int(v.get('batchSize',1),'batchSize',1,4096)
    return v,w,h,seed,steps,cfg,sampler,scheduler,batch,warnings


def _node(g,kind,title,x,y,ins,outs,fields,widgets=None):
    return g.add(kind,title,[x,y],ins,outs,fields,widgets)


def _notes(g,title,body):
    g.note(title,body,[-950,750])


def _source_name(spec,key):
    x=spec.get(key)
    if not isinstance(x,str) or not x.strip():
        raise ModelResolutionError('DT source architecture specification missing '+key)
    return x  # EXACT DT name, without extension, path, or casing modification.


def _lora_chain(g,data,model,clip,family,ct,notices):
    v = data.get('v2') if isinstance(data.get('v2'), dict) else {}
    source_loras = v.get('loras')
    if source_loras is None:
        return model, clip
    if not isinstance(source_loras,list):raise ModelResolutionError('malformed LoRA list')
    for index,row in enumerate(source_loras,1):
        if not isinstance(row,dict) or not isinstance(row.get('file'),str) or not row.get('file'):
            notices.append('Unparseable LoRA entry %d: retained in DT provenance only'%index);continue
        name=row['file'];mode=row.get('mode')
        if mode=='refiner':
            notices.append('%s applies to refiner; not connected to base sampler'%name);continue
        if mode not in ('base','all'):
            notices.append('%s has unresolved stage mode %r; not connected'%(name,mode));continue
        try:
            strength=_float(row.get('weight'),'LoRA '+name,ct)
        except (ConversionError, ValueError, TypeError):
            notices.append('%s has invalid weight %r; not connected'%(name,row.get('weight')));continue
        # DT already validated this LoRA/model combination when it generated
        # the source image. Preserve the source LoRA name and weight exactly;
        # no external LoRA registry is read or needed.
        if family=='sdxl':
            # DT's single LoRA strength has no separate CLIP strength. ComfyUI
            # exposes separate strengths, so use same value with explicit note.
            n=_node(g,'LoraLoader','DT LoRA %d'%index,-400,index*220,
                    [('model','MODEL'),('clip','CLIP')],[('MODEL','MODEL'),('CLIP','CLIP')],
                    {'lora_name':name,'strength_model':strength,'strength_clip':strength},
                    [name,strength,strength])
            g.connect(model,'MODEL',n,'model');g.connect(clip,'CLIP',n,'clip')
            clip=n
            notices.append('%s: DT single LoRA weight copied to model and CLIP strengths; target split not specified by DT'%name)
        else:
            # Matches official Qwen Image LoRA and core model-only LoRA node;
            # individual DT LoRA file compatibility is NOT guaranteed.
            n=_node(g,'LoraLoaderModelOnly','DT LoRA %d'%index,-400,index*220,
                    [('model','MODEL')],[('MODEL','MODEL')],
                    {'lora_name':name,'strength_model':strength},[name,strength])
            g.connect(model,'MODEL',n,'model')
            notices.append('%s: connected model-only per architecture topology, target LoRA file may need manual selection'%name)
        model=n
    return model,clip


def _encode(g,clip,text,title,y):
    n=_node(g,'CLIPTextEncode',title,200,y,[('clip','CLIP')],[('CONDITIONING','CONDITIONING')],{'text':text},[text])
    g.connect(clip,'CLIP',n,'clip');return n


def _sdxl_encode(g,clip,d,positive,y,w,h):
    v = d.get('v2') if isinstance(d.get('v2'), dict) else {}
    text = str(d.get('c' if positive else 'uc') or '')
    # Do not presume independently-recorded positive encoder texts also
    # describe the negative branch; apply the extra fields on positive only.
    l=(v.get('clipLText') or '') if positive and v.get('separateClipL') else text
    global_text=(v.get('openClipGText') or '') if positive and v.get('separateOpenClipG') else text
    fields={'width':w,'height':h,'crop_w':int(v.get('cropLeft') or 0),
            'crop_h':int(v.get('cropTop') or 0),'target_width':w,'target_height':h,
            'text_g':global_text,'text_l':l}
    n=_node(g,'CLIPTextEncodeSDXL','SDXL '+('Positive' if positive else 'Negative'),200,y,
            [('clip','CLIP')],[('CONDITIONING','CONDITIONING')],fields,list(fields.values()))
    g.connect(clip,'CLIP',n,'clip');return n


def _zero_negative(g,pos):
    neg=_node(g,'ConditioningZeroOut','Zero negative conditioning',200,450,
              [('conditioning','CONDITIONING')],[('CONDITIONING','CONDITIONING')],{},[])
    g.connect(pos,'CONDITIONING',neg,'conditioning');return neg


def _sample_and_save(g,m,pos,neg,vae,w,h,batch,seed,steps,cfg,sampler,scheduler,family):
    latent_type=('EmptyLatentImage' if family=='sdxl' else
                 'EmptyFlux2LatentImage' if family=='flux2_4b' else 'EmptySD3LatentImage')
    latent=_node(g,latent_type,'Source dimensions',180,660,[],[('LATENT','LATENT')],
                 {'width':w,'height':h,'batch_size':batch},[w,h,batch])
    sampler_node=_node(g,'KSampler','Source sampler',710,180,
        [('model','MODEL'),('positive','CONDITIONING'),('negative','CONDITIONING'),('latent_image','LATENT')],
        [('LATENT','LATENT')],{'seed':seed,'steps':steps,'cfg':cfg,'sampler_name':sampler,
                             'scheduler':scheduler,'denoise':1.},
        [seed,'fixed',steps,cfg,sampler,scheduler,1.])
    for src,out,dst in [(m,'MODEL','model'),(pos,'CONDITIONING','positive'),
                         (neg,'CONDITIONING','negative'),(latent,'LATENT','latent_image')]:
        g.connect(src,out,sampler_node,dst)
    dec=_node(g,'VAEDecode','Decode',1190,180,
              [('samples','LATENT'),('vae','VAE')],[('IMAGE','IMAGE')],{},[])
    g.connect(sampler_node,'LATENT',dec,'samples');g.connect(vae,'VAE',dec,'vae')
    save=_node(g,'SaveImage','Save Image',1580,180,[('images','IMAGE')],[],
               {'filename_prefix':'ComfyThings'},['ComfyThings'])
    g.connect(dec,'IMAGE',save,'images')



def _ct_flux2_sample_and_save(g, model, positive, negative, vae,
                              w,h,batch,seed,steps,cfg,sampler):
    """Stock ComfyUI FLUX.2 Klein 4B sampling topology.

    ComfyUI's published FLUX.2 Klein 4B text-to-image templates use
    CFGGuider -> SamplerCustomAdvanced with Flux2Scheduler, KSamplerSelect,
    RandomNoise and EmptyFlux2LatentImage. Keeping this topology (rather
    than generic KSampler's standard scheduler) matters for FLUX.2.
    Source sampler/schedule semantics may not exactly coincide with Draw Things.
    """
    latent=_node(g,'EmptyFlux2LatentImage','Source dimensions',170,660,[],
                 [('LATENT','LATENT')],
                 {'width':w,'height':h,'batch_size':batch},[w,h,batch])
    guider=_node(g,'CFGGuider','FLUX.2 conditioning',720,90,
                 [('model','MODEL'),('positive','CONDITIONING'),('negative','CONDITIONING')],
                 [('GUIDER','GUIDER')],{'cfg':cfg},[cfg])
    g.connect(model,'MODEL',guider,'model')
    g.connect(positive,'CONDITIONING',guider,'positive')
    g.connect(negative,'CONDITIONING',guider,'negative')
    selector=_node(g,'KSamplerSelect','Source sampler',720,300,[],
                   [('SAMPLER','SAMPLER')],{'sampler_name':sampler},[sampler])
    sched=_node(g,'Flux2Scheduler','FLUX.2 schedule',720,440,[],
                [('SIGMAS','SIGMAS')],{'steps':steps,'width':w,'height':h},
                [steps,w,h])
    noise=_node(g,'RandomNoise','Source seed',720,640,[],
                [('NOISE','NOISE')],{'noise_seed':seed},[seed,'fixed'])
    sampler_node=_node(g,'SamplerCustomAdvanced','FLUX.2 sampler',1100,180,
                 [('noise','NOISE'),('guider','GUIDER'),('sampler','SAMPLER'),
                  ('sigmas','SIGMAS'),('latent_image','LATENT')],
                 [('output','LATENT'),('denoised_output','LATENT')],{},[])
    for src,port,dest in ((noise,'NOISE','noise'),(guider,'GUIDER','guider'),
                          (selector,'SAMPLER','sampler'),(sched,'SIGMAS','sigmas'),
                          (latent,'LATENT','latent_image')):
        g.connect(src,port,sampler_node,dest)
    decoder=_node(g,'VAEDecode','Decode',1480,180,
                  [('samples','LATENT'),('vae','VAE')],[('IMAGE','IMAGE')],{},[])
    g.connect(sampler_node,'output',decoder,'samples')
    g.connect(vae,'VAE',decoder,'vae')
    save=_node(g,'SaveImage','Save Image',1870,180,
               [('images','IMAGE')],[],{'filename_prefix':'ComfyUI'},['ComfyUI'])
    g.connect(decoder,'IMAGE',save,'images')

def build(d,spec,ct):
    """Return (workflow, API, notes). No target-environment filename guessing."""
    d=dict(d);d['_family']=spec['version'];arch=ARCH.get(spec['version'])
    if not arch:raise ModelResolutionError('model architecture not supported')
    v,w,h,seed,steps,cfg,sampler,scheduler,batch,notices=_common(d,ct)
    g=ct.Graph();name=str(d.get('model') or '')
    if arch=='sdxl':
        load=_node(g,'CheckpointLoaderSimple','DT SDXL checkpoint',-830,-120,[],
                   [('MODEL','MODEL'),('CLIP','CLIP'),('VAE','VAE')],{'ckpt_name':name},[name])
        model=clip=vae=load
        if spec.get('autoencoder'):
            vae=_node(g,'VAELoader','DT registered VAE',-830,340,[],[('VAE','VAE')],
                      {'vae_name':spec['autoencoder']},[spec['autoencoder']])
        model,clip=_lora_chain(g,d,model,clip,arch,ct,notices)
        pos=_sdxl_encode(g,clip,d,True,20,w,h)
        neg=_sdxl_encode(g,clip,d,False,320,w,h)
        if spec.get('text_encoder'):notices.append('DT registers a separate SDXL text encoder; checkpoint CLIP compatibility must be selected in ComfyUI')
    else:
        text=_source_name(spec,'text_encoder');vae_name=_source_name(spec,'autoencoder')
        model=_node(g,'UNETLoader','DT diffusion model',-850,-120,[],[('MODEL','MODEL')],
                    {'unet_name':name,'weight_dtype':'default'},[name,'default'])
        if arch=='flux1':
            clip_l=_source_name(spec,'clip_encoder')
            clip=_node(g,'DualCLIPLoader','DT FLUX text encoders',-850,110,[],[('CLIP','CLIP')],
                       {'clip_name1':clip_l,'clip_name2':text,'type':'flux','device':'default'},
                       [clip_l,text,'flux','default'])
        else:
            clip=_node(g,'CLIPLoader','DT text encoder',-850,110,[],[('CLIP','CLIP')],
                       {'clip_name':text,'type':'lumina2' if arch=='z_image' else 'flux2' if arch=='flux2_4b' else 'qwen_image','device':'default'},
                       [text,'lumina2' if arch=='z_image' else 'flux2' if arch=='flux2_4b' else 'qwen_image','default'])
        vae=_node(g,'VAELoader','DT registered VAE',-850,350,[],[('VAE','VAE')],
                  {'vae_name':vae_name},[vae_name])
        model,clip=_lora_chain(g,d,model,clip,arch,ct,notices)
        if arch in ('z_image','qwen_image'):
            raw_shift = v.get('shift') if v.get('shift') is not None else d.get('shift')
            if raw_shift is not None:
                shift = _float(raw_shift, 'DT shift', ct, 0, 100)
                flow = _node(g, 'ModelSamplingAuraFlow', 'Flow sampling (recorded shift)', 200, -180,
                             [('model', 'MODEL')], [('MODEL', 'MODEL')], {'shift': shift}, [shift])
                g.connect(model, 'MODEL', flow, 'model'); model = flow
            else:
                notices.append('DT shift not recorded; ModelSamplingAuraFlow omitted')
            if v.get('resolutionDependentShift'):
                notices.append('DT resolutionDependentShift enabled; numerical equivalence to ComfyUI fixed shift is NOT established')
        pos=_encode(g,clip,str(d.get('c') or ''),'Positive Prompt',160)
        if arch=='flux1':
            raw_guidance = v.get('guidanceEmbed')
            if raw_guidance is not None:
                guidance = _float(raw_guidance, 'DT guidanceEmbed', ct, 0, 100)
                gf = _node(g, 'FluxGuidance', 'DT embedded guidance', 500, 160,
                           [('conditioning', 'CONDITIONING')], [('CONDITIONING', 'CONDITIONING')],
                           {'guidance': guidance}, [guidance])
                g.connect(pos, 'CONDITIONING', gf, 'conditioning'); pos = gf
            else:
                notices.append('DT guidanceEmbed not recorded; FluxGuidance node omitted')
            if cfg!=1: notices.append('FLUX.1 KSampler CFG fixed at 1; DT CFG %.6g preserved here (not mapped directly)'%cfg)
            cfg=1.0
            if d.get('uc'):notices.append('DT negative text preserved in metadata; FLUX.1 flow uses zero-negative conditioning')
            neg=_zero_negative(g,pos)
        else:
            use_neg_text = arch == 'flux2_4b' or (bool(d.get('uc')) and not v.get('zeroNegativePrompt'))
            neg = _encode(g, clip, str(d.get('uc') or ''), 'Negative Prompt', 450) if use_neg_text else _zero_negative(g, pos)
            if arch != 'flux2_4b' and v.get('zeroNegativePrompt') and d.get('uc'):
                notices.append('DT zeroNegativePrompt enabled; negative text saved in metadata but zero conditioning used')
    if arch=='flux2_4b':
        _ct_flux2_sample_and_save(g,model,pos,neg,vae,w,h,batch,seed,steps,cfg,sampler)
        notices.append('ComfyUI native FLUX.2 Klein 4B topology: Qwen3-4B CLIPLoader(type=flux2), EmptyFlux2LatentImage, Flux2Scheduler and SamplerCustomAdvanced. Original Draw Things schedule may differ; check before running.')
    else:
        _sample_and_save(g,model,pos,neg,vae,w,h,batch,seed,steps,cfg,sampler,scheduler,arch)
    notices.append('DT filenames retained verbatim; choose corresponding installed ComfyUI-compatible weights manually when needed')
    _notes(g,'Architecture details — '+arch.upper(),
        'ARCHITECTURE from explicit DT model registration: '+spec['version']+'\n'
        'Model: '+name+'\n'
        'DT filenames are not evidence of ComfyUI-loadable weights.\n'
        'Execution depends on compatible installed ComfyUI weights.\n'
        'Generation metadata, detailed LoRA weights and original settings preserved in source.\n'+
        '\n'.join('- '+x for x in notices))
    wf,api=g.finish()
    return wf,api,notices


def one(d,ct,resolved=None):
    filename=str(d.get('model') or '')
    spec,origin=model_spec(filename,resolved)
    state=generation_class(d)
    row={'model':filename,'source_family':None if spec is None else spec.get('version'),
         'identification':origin,'generation_class':state,'status':None,'notes':[]}
    if spec is None:
        row['status']='family_unknown_or_conflicted';return row,None
    if spec.get('version') not in ARCH:
        row['status']='family_not_implemented';return row,None
    if state!='basic_text_to_image':
        row['status']='additional_source_stages';return row,None
    try:
        wf,api,notices=build(d,spec,ct)
    except (ModelResolutionError,ct.ConversionError,ValueError,TypeError) as exc:
        row['status']='graph_not_built';row['notes']=[str(exc)];return row,None
    row['status']='structural_graph_built_unverified_in_comfyui'
    row['notes']=notices
    row['node_types']=dict(sorted(Counter(n['type'] for n in wf['nodes']).items()))
    return row,(wf,api)




_CT_CHECK_BEFORE_RUNNING = (
    'Workflow reconstructed using available Draw Things generation information. '
    'Please review the nodes and settings for accuracy before running.'
)


def _ct_generation_record_note(meta, interpretation, reasons, extra=None):
    """One source-faithful, readable note; no categorical execution claims."""
    lines = [interpretation, 'Reconstruction details: ' + str(reasons),
             '', 'ORIGINAL GENERATION',
             'Model: ' + str(meta.get('model') or '(not recorded)')]
    for title, key in (('Resolution', 'size'), ('Seed', 'seed'), ('Steps', 'steps'),
                       ('Sampler', 'sampler'), ('Guidance/CFG', 'scale'),
                       ('Denoising strength', 'strength')):
        if meta.get(key) is not None:
            lines.append(title + ': ' + str(meta[key]))
    if extra:
        lines.extend(['', 'CONVERSION DETAILS', *extra])
    v = meta.get('v2')
    if isinstance(v, dict) and v.get('loras'):
        lines.extend(['', 'ORIGINAL LORAS'])
        for l in v['loras']:
            if isinstance(l, dict):
                lines.append('%s | weight=%s | stage=%s' % (
                    l.get('file'), l.get('weight'), l.get('mode')))
            else:
                lines.append(str(l))
    lines.extend(['', 'POSITIVE PROMPT', str(meta.get('c') or '(empty)'),
                  '', 'NEGATIVE PROMPT', str(meta.get('uc') or '(empty)'),
                  '', 'COMPLETE ORIGINAL DRAW THINGS METADATA (JSON)',
                  'Original settings are also embedded in the PNG independently:',
                  json.dumps(meta, ensure_ascii=False, indent=2, allow_nan=False)])
    return '\n'.join(lines)


def _ct_best_effort_baseline(meta, dims, reason, family=None):
    """Connected basic text-to-image pipeline, plus explicit uncertainty warning.

    The model/encoder/latent choices use authoritative architecture data when
    available. A family without a supported graph uses provisional checkpoint
    topology; no attempt is made to assert its architecture or original stages.
    """
    ct = _ct_sys.modules[__name__]
    g = Graph()
    notes = []
    d = dict(meta)
    if not re.fullmatch(r'\d+x\d+', str(d.get('size') or '')):
        d['size'] = '%dx%d' % dims
        notes.append('Original canvas dimensions were missing; used exported image dimensions.')
    try:
        v,w,h,seed,steps,cfg,sampler,scheduler,batch,warnings=_common(d,ct)
    except (ConversionError, ModelResolutionError, ValueError, TypeError, OverflowError) as exc:
        # Better to keep the original information than construct corrupt fields.
        g.note('Generation information', _ct_generation_record_note(meta,
               'Only the available generation details were recovered.',
               str(exc)), [35, 80])
        wf,api=g.finish()
        return wf,api,[str(reason),str(exc)]
    notes.extend(warnings)
    name=str(d.get('model') or '')
    ckpt=_node(g,'CheckpointLoaderSimple','Provisional checkpoint',40,60,[],
               [('MODEL','MODEL'),('CLIP','CLIP'),('VAE','VAE')],
               {'ckpt_name':name},[name])
    model=clip=vae=ckpt
    if family:
        notes.append('Model family %s is identified, but no architecture-specific native ComfyUI graph is implemented for it; provisional checkpoint topology used, review loaders and compatible weights.' % family)
    else:
        notes.append('Provisional checkpoint-based ComfyUI topology used because the Draw Things model family could not be identified definitively; check the model architecture and change the loaders if necessary.')
    v=d.get('v2') if isinstance(d.get('v2'),dict) else {}
    if v.get('loras'):
        try:
            model,clip=_lora_chain(g,d,model,clip,'sdxl',ct,notes)
        except (ValueError,TypeError,ConversionError) as exc:
            notes.append('LoRA settings preserved in the metadata; could not construct all loaders: '+str(exc))
    pos=_encode(g,clip,str(d.get('c') or ''),'Positive Prompt',120)
    neg=_encode(g,clip,str(d.get('uc') or ''),'Negative Prompt',350)
    _sample_and_save(g,model,pos,neg,vae,w,h,batch,seed,steps,cfg,sampler,scheduler,'sdxl')
    g.note('Generation information', _ct_generation_record_note(
        meta, 'Best-effort ComfyUI workflow reconstructed from source values.',
        reason, notes), [35,900])
    wf,api=g.finish()
    return wf,api,[str(reason), *notes]


def _ct_best_effort_known(meta, dims, reason, spec):
    """Use the architecture's connected native template even if advanced
    second-stage operations cannot be replicated from source materials."""
    ct = _ct_sys.modules[__name__]
    d = dict(meta)
    if not re.fullmatch(r'\d+x\d+', str(d.get('size') or '')):
        d['size'] = '%dx%d' % dims
    try:
        wf,api,warnings=build(d,spec,ct)
    except (ConversionError, ModelResolutionError, ValueError, TypeError, OverflowError) as exc:
        # Do not silently substitute an SD checkpoint for a known FLUX/Qwen/etc.
        g=Graph()
        g.note('Generation information', _ct_generation_record_note(
            meta,'Available Draw Things parameters recovered.',
            '%s; %s' % (reason, exc)), [35,80])
        wf,api=g.finish()
        return wf,api,[str(reason),str(exc)]
    notice='A baseline text-to-image path was reconstructed; source-image, upscale, multistage or control stages may require further manual adaptation.'
    notes=[notice, reason, *warnings]
    for n in wf['nodes']:
        if n['type']=='Note':
            n['widgets_values']=[_ct_generation_record_note(
                meta,'Best-effort architecture-aware reconstruction.',reason,notes)]
    return wf,api,notes


def _ct_profile_operations(meta):
    """Observed Draw Things processing operations; a config toggle alone
    does not prove that an optional stage actually ran.
    """
    profile = meta.get('profile')
    if not isinstance(profile, dict):
        return None
    timings = profile.get('timings')
    if not isinstance(timings, list):
        return None
    return {row.get('name') for row in timings if isinstance(row, dict)
            and isinstance(row.get('name'), str)}


def _ct_replace_input_source(g, dest, socket, src, output):
    """Replace a connected native-node input without renumbering Comfy links.

    Retaining the link ID ensures canvas and API graphs remain identical, and
    untouched architecture nodes keep their original IDs and connections.
    """
    target = g.nodes[dest - 1]
    ports = [i for i, port in enumerate(target['inputs']) if port['name'] == socket]
    if len(ports) != 1:
        raise ModelResolutionError('missing target port ' + socket)
    ti = ports[0]
    old_link_id = target['inputs'][ti]['link']
    if old_link_id is None:
        raise ModelResolutionError('cannot substitute unconnected target port ' + socket)
    link = g.links[old_link_id - 1]
    if link[0] != old_link_id or link[3] != dest or link[4] != ti:
        raise ModelResolutionError('graph link table is inconsistent')
    old_source_id, old_out_idx, typ = link[1], link[2], link[5]
    source_ports = [i for i, port in enumerate(g.nodes[src - 1]['outputs']) if port['name'] == output]
    if len(source_ports) != 1:
        raise ModelResolutionError('missing source output ' + output)
    oi = source_ports[0]
    if g.nodes[src - 1]['outputs'][oi]['type'] != typ:
        raise ModelResolutionError('source output type does not match target')
    old_out = g.nodes[old_source_id - 1]['outputs'][old_out_idx]
    old_out['links'].remove(old_link_id)
    if not old_out['links']:
        old_out['links'] = None
    new_out = g.nodes[src - 1]['outputs'][oi]
    new_out['links'] = (new_out['links'] or []) + [old_link_id]
    link[1], link[2] = src, oi
    g.api[str(dest)]['inputs'][socket] = [str(src), oi]


def _ct_role(g, node_id, role):
    # Cosmetic layout identifier; never changes the node type or API prompt.
    g.nodes[node_id - 1]['properties']['comfythings_stage'] = role
    return node_id


def _ct_add_multistage(wf, api, meta, dims):
    """Best-effort, source-evidenced Hires Fix and model-upscaling stages.

    Keep ComfyUI-native connected nodes, all source filenames unchanged, and
    preserve the unaltered original generation record independently. Hires
    second-pass is enabled only when both first-pass metadata and the recorded
    processing history support it; no `stage2Steps` guesses are made.
    """
    v = meta.get('v2') if isinstance(meta.get('v2'), dict) else {}
    events = _ct_profile_operations(meta)
    base_match = re.fullmatch(r'(\d+)x(\d+)', str(meta.get('size') or ''))
    if base_match:
        base_w, base_h = (int(x) for x in base_match.groups())
    elif dims and dims[0] > 0 and dims[1] > 0:
        base_w, base_h = dims
    else:
        return wf, api, []
    output_w, output_h = dims
    g = Graph()
    g.nodes, g.links, g.api = wf['nodes'], wf['links'], api
    node_by_id = {n['id']: n for n in g.nodes}
    notices = []
    samplers = [n for n in g.nodes if n['type'] == 'KSampler']
    decoders = [n for n in g.nodes if n['type'] == 'VAEDecode']
    savers = [n for n in g.nodes if n['type'] == 'SaveImage']
    if len(savers) != 1 or len(decoders) != 1:
        return wf, api, notices
    save_id = savers[0]['id']
    final_decode = decoders[0]
    decode_id = final_decode['id']
    # Find the VAE loader connected to the actual decoder, not an unused VAE.
    vae_link = next((l for l in g.links if l[3] == decode_id and
                     final_decode['inputs'][l[4]]['name'] == 'vae'),None)
    vae_id = vae_link[1] if vae_link else None
    vae_out = node_by_id[vae_id]['outputs'][vae_link[2]]['name'] if (vae_link and vae_id in node_by_id) else None

    hires_enabled = v.get('hiresFix') is True or (v.get('hiresFix') is None and meta.get('hires_fix') is True)
    second_pass_recorded = bool(events is not None and {'second_pass_sampling','second_pass_image_encoded'} <= events)
    if hires_enabled:
        if events is not None and not second_pass_recorded:
            notices.append('Hires Fix was enabled in settings, but the recorded processing profile does not contain a second sampling pass; no extra sampler was invented.')
        elif not samplers or len(samplers)!=1 or vae_id is None:
            notices.append('Hires Fix settings preserved, but no standard first sampler and VAE were available to extend.')
        else:
            try:
                first_w = int(v.get('hiresFixWidth'))
                first_h = int(v.get('hiresFixHeight'))
                strength = _as_float(v.get('hiresFixStrength',meta.get('second_stage_strength')),
                                     'Hires Fix second-pass strength', 0,1)
                if not (first_w >= 16 and first_h >= 16 and first_w <= base_w and first_h <= base_h
                        and all(n % 8 == 0 for n in (first_w,first_h,base_w,base_h))
                        and strength > 0):
                    raise ValueError('invalid first-pass dimensions or second-pass strength')
                first_sampler = samplers[0]
                first_id = first_sampler['id']
                first_latent_link = next(l for l in g.links if l[3] == first_id
                    and first_sampler['inputs'][l[4]]['name'] == 'latent_image')
                first_latent_id = first_latent_link[1]
                first_latent = node_by_id[first_latent_id]
                if first_latent['type'] not in ('EmptyLatentImage','EmptySD3LatentImage'):
                    raise ValueError('source latent type unavailable for Hires Fix')
                # Validate existing sampler inputs BEFORE mutating first_latent.
                sampler_sources={}
                for l in g.links:
                    if l[3]==first_id:
                        key=first_sampler['inputs'][l[4]]['name']
                        sampler_sources[key]=(l[1],node_by_id[l[1]]['outputs'][l[2]]['name'])
                for name in ('model','positive','negative'):
                    if name not in sampler_sources:
                        raise ValueError('first-pass sampler missing '+name)
                first_latent['widgets_values'][:2] = [first_w,first_h]
                g.api[str(first_latent_id)]['inputs'].update(width=first_w,height=first_h)
                first_dec = _ct_role(g,g.add('VAEDecode','First-pass decode',[3000,60],
                    [('samples','LATENT'),('vae','VAE')],[('IMAGE','IMAGE')],{},[]),'first_decode')
                g.connect(first_id,'LATENT',first_dec,'samples')
                g.connect(vae_id,vae_out,first_dec,'vae')
                scale = _ct_role(g,g.add('ImageScale','Resize for second pass',[3400,60],
                    [('image','IMAGE')],[('IMAGE','IMAGE')],
                    {'upscale_method':'bilinear','width':base_w,'height':base_h,'crop':'center'},
                    ['bilinear',base_w,base_h,'center']),'hires_resize')
                g.connect(first_dec,'IMAGE',scale,'image')
                enc = _ct_role(g,g.add('VAEEncode','Encode second pass',[3800,60],
                    [('pixels','IMAGE'),('vae','VAE')],[('LATENT','LATENT')],{},[]),'hires_encode')
                g.connect(scale,'IMAGE',enc,'pixels')
                g.connect(vae_id,vae_out,enc,'vae')
                original=g.api[str(first_id)]['inputs']
                sd={k:original[k] for k in ('seed','steps','cfg','sampler_name','scheduler')}
                extra = dict(sd,denoise=strength)
                second = _ct_role(g,g.add('KSampler','Second sampling pass',[4200,60],
                    [('model','MODEL'),('positive','CONDITIONING'),('negative','CONDITIONING'),('latent_image','LATENT')],
                    [('LATENT','LATENT')],extra,
                    [sd['seed'],'fixed',sd['steps'],sd['cfg'],sd['sampler_name'],sd['scheduler'],strength]),'hires_second_sampler')
                for key in ('model','positive','negative'):
                    src,op=sampler_sources[key]
                    g.connect(src,op,second,key)
                g.connect(enc,'LATENT',second,'latent_image')
                _ct_replace_input_source(g,decode_id,'samples',second,'LATENT')
                final_decode['properties']['comfythings_stage']='final_decode'
                notices.append('Connected Hires Fix: first pass %dx%d, resize to %dx%d, VAE re-encode, second sampling denoise %.6g. Second-pass sampler/steps reused provisionally from first pass; stage2Steps was not assumed to mean Hires steps.'%(first_w,first_h,base_w,base_h,strength))
                if events is None:
                    notices.append('Hires Fix processing profile unavailable; two-pass path is inferred from the enabled configuration.')
            except (ValueError,TypeError,OverflowError,ConversionError,ModelResolutionError,StopIteration) as exc:
                # Note: shape changes should not be made on an invalid graph.
                # Inputs are prevalidated above for known, supported histories.
                notices.append('Hires Fix settings retained; two-pass construction needs review: '+str(exc))

    upscaler = v.get('upscaler') or meta.get('upscaler')
    if isinstance(upscaler,str) and upscaler.strip():
        if events is not None and 'image_upscaled' not in events:
            notices.append('An upscaler was configured, but the processing profile does not record an upscaling operation; did not add an unobserved stage.')
        else:
            # Distinct Draw Things .ckpt filenames are not necessarily
            # ComfyUI loadable: preserve the exact source file reference.
            loader = _ct_role(g,g.add('UpscaleModelLoader','Source upscale model',[3000,480],[],
                 [('UPSCALE_MODEL','UPSCALE_MODEL')],{'model_name':upscaler},[upscaler]),'upscaler_loader')
            scale_model = _ct_role(g,g.add('ImageUpscaleWithModel','Source upscaler',[3400,480],
                 [('upscale_model','UPSCALE_MODEL'),('image','IMAGE')],[('IMAGE','IMAGE')],{},[]),'upscale_model')
            g.connect(loader,'UPSCALE_MODEL',scale_model,'upscale_model')
            g.connect(decode_id,'IMAGE',scale_model,'image')
            final_image = scale_model
            if output_w > 0 and output_h > 0:
                exact = _ct_role(g,g.add('ImageScale','Exported image dimensions',[3800,480],
                    [('image','IMAGE')],[('IMAGE','IMAGE')],
                    {'upscale_method':'lanczos','width':output_w,'height':output_h,'crop':'center'},
                    ['lanczos',output_w,output_h,'center']),'post_upscale_resize')
                g.connect(scale_model,'IMAGE',exact,'image')
                final_image = exact
            _ct_replace_input_source(g,save_id,'images',final_image,'IMAGE')
            factor=v.get('upscalerScaleFactor')
            notices.append('Connected post-generation model upscale: original DT model %s; final exported pixels %dx%d (source canvas %dx%d). UpscaleModelLoader expects a compatible ComfyUI upscale model; select it manually. Reported source scale factor: %s.'%(
                upscaler,output_w,output_h,base_w,base_h,str(factor)))
            if events is None:
                notices.append('No detailed processing profile; upscaler stage inferred from source settings.')
    if 'face_restored' in (events or set()) or v.get('faceRestoration'):
        notices.append('Source face-restoration setting/stage remains in metadata; vanilla ComfyUI has no equivalent built-in restoration model node. Face-restoration operation was not invented.')
    if v.get('tiledDiffusion'):
        notices.append('Source tiled diffusion settings remain in metadata; tiled diffusion is not modeled by these standard ComfyUI nodes.')
    if notices:
        if not any(n['type']=='Note' for n in g.nodes):
            g.note('Generation information','Original Draw Things generation settings retained.',[20,1000])
        for n in g.nodes:
            if n['type']=='Note':
                n['widgets_values']=[str(n['widgets_values'][0]) + '\n\nMULTISTAGE CONVERSION\n' + '\n'.join('- '+v for v in notices)]
                break
    wf['last_node_id']=len(g.nodes)
    wf['last_link_id']=len(g.links)
    validate_graph(wf,api)
    return wf,api,notices


def _ct_architecture_graph(meta, dims, resolved=None):
    """Connected, architecture-aware best-effort graph, with source-evidenced stages."""
    ct=_ct_sys.modules[__name__]
    try:
        item,graph=one(meta,ct,resolved)
    except Exception as exc:
        item={'status':'generation_settings_need_review','identification':str(exc),
              'source_family':None,'notes':[]}
        graph=None
    family=item.get('source_family')
    if graph is not None:
        wf,api=graph
        notes=item.get('notes',[])
        status='architecture_graph'
    else:
        reasons='; '.join(filter(None,[str(item.get('status') or ''),
                 str(item.get('identification') or ''),
                 *(str(v) for v in item.get('notes',[]))]))
        spec,_=model_spec(str(meta.get('model') or ''),resolved)
        if spec is not None and spec.get('version') in ARCH and item.get('status') != 'graph_not_built':
            wf,api,notes=_ct_best_effort_known(meta,dims,reasons,spec)
            status='architecture_graph_best_effort'
        else:
            wf,api,notes=_ct_best_effort_baseline(meta,dims,reasons,family)
            status='best_effort_checkpoint_baseline'
    wf,api,stage_notes=_ct_add_multistage(wf,api,meta,dims)
    if stage_notes:
        status += '_multistage'
    return wf,api,[*notes,*stage_notes],status,family

# --- ComfyUI workflow presentation and provenance ---
# Post-processing affects canvas metadata and SaveImage's default basename only.
# It deliberately leaves sampling graphs, model names, links, steps, and tensor
# processing untouched. The original Draw Things source history/XMP is unchanged.
_CT_WORKFLOW_ATTRIBUTION = 'This workflow was converted from Draw Things by ComfyThings'
_CT_WORKFLOW_LAYOUT_REVISION = 'ComfyThings-v1.01-model-family-resolver'


def _ct_text_wrapped_rows(text, available_chars):
    """Estimate visible lines for a multi-line prompt in a ComfyUI text widget."""
    raw = str(text or '').split('\n')
    return max(1, sum(max(1, math.ceil(len(line) / available_chars)) for line in raw))


def _ct_fit_prompt_node(node):
    """Display up to 16 lines for long prompts, not 16 blank rows for short ones."""
    kind = node['type']
    if kind not in ('CLIPTextEncode', 'CLIPTextEncodeSDXL'):
        return
    vals = node.get('widgets_values_named', {})
    if not vals:
        names = ('text_g', 'text_l') if kind == 'CLIPTextEncodeSDXL' else ('text',)
        fields = (node.get('widgets_values') or [])
        if kind == 'CLIPTextEncodeSDXL' and len(fields) >= 2:
            vals = dict(zip(names, fields[-2:]))
        elif fields:
            vals = {'text': fields[0]}
    if kind == 'CLIPTextEncode':
        # A text field uses roughly 50-55 characters per row at a 410px width.
        node['size'] = [425, 110 + 20 * min(16, max(2, _ct_text_wrapped_rows(vals.get('text', ''), 54)))]
    else:
        # The SDXL node has a larger controls area and two separate text fields.
        # Count visible rows of both while allowing each to remain compact.
        rows_g = min(16, max(2, _ct_text_wrapped_rows(vals.get('text_g', ''), 54)))
        rows_l = min(16, max(2, _ct_text_wrapped_rows(vals.get('text_l', ''), 54)))
        node['size'] = [440, 255 + 19 * (rows_g + rows_l)]


def _ct_one_workflow_note(workflow):
    """Keep ONE provenance panel to the LEFT of all functional ComfyUI nodes.

    The panel starts level with the source/model nodes. It deliberately does not
    occupy a 'last stage' position or appear below the generated image path.
    This is display-only; there are no Note links or sampling consequences.
    """
    existing = [n for n in workflow['nodes'] if n['type'] == 'Note']
    ordinary = [n for n in workflow['nodes'] if n['type'] != 'Note']
    lines = [_CT_WORKFLOW_ATTRIBUTION]
    if ordinary or any(
        str((n.get('widgets_values') or [''])[0]).startswith('Only the available generation details')
        for n in existing
    ):
        lines.append(_CT_CHECK_BEFORE_RUNNING)
    for n in existing:
        value = n.get('widgets_values', [''])
        value = str(value[0]) if value else ''
        if value.startswith(_CT_WORKFLOW_ATTRIBUTION):
            value = value[len(_CT_WORKFLOW_ATTRIBUTION):].lstrip('\n')
        heading = str(n.get('title') or n['type']).strip()
        if value:
            lines += ['', heading, value]
    body = '\n'.join(lines).rstrip()
    wrapped_rows = _ct_text_wrapped_rows(body, 84)
    height = min(900, max(175, 95 + 16 * wrapped_rows))
    width = 660 if not ordinary else 485
    note_x = 40
    note_y = 60
    if ordinary:
        left = min(float(n['pos'][0]) for n in ordinary)
        top = min(float(n['pos'][1]) for n in ordinary)
        # The entire graph stays to the RIGHT of the informational panel,
        # including when an architecture builder supplies negative positions.
        # Avoid a second, redundant 500px shift when the semantic layout
        # already reserved a lane for the panel.
        dx = max(0, int(note_x + width + 100 - left))
        if dx:
            for n in ordinary:
                n['pos'][0] += dx
        note_y = max(40, int(top))
    nid = max([n['id'] for n in ordinary], default=0) + 1
    note = {
        'id': nid, 'type': 'Note', 'title': 'ComfyThings — Conversion Information',
        'pos': [note_x, note_y], 'size': [width, height],
        'flags': {}, 'order': max([n['order'] for n in ordinary], default=-1) + 1,
        'mode': 0, 'inputs': [], 'outputs': [],
        'properties': {'Node name for S&R': 'Note'},
        'widgets_values': [body],
    }
    if any(n['id'] in (ln[1], ln[3]) for n in existing for ln in workflow['links']):
        raise ConversionError('Note node has unexpected links')
    workflow['nodes'] = ordinary + [note]
    workflow['last_node_id'] = max(n['id'] for n in workflow['nodes'])


def _ct_layout_architecture(workflow):
    """Readable left-to-right stages, not snake-folding based on graph depth.

    Primary design rules:
      - provenance Note in a dedicated far-left lane (placed after this pass);
      - first row is MODEL -> LoRA -> PROMPTS/CONDITIONING -> SAMPLER;
      - Hires Fix, if present, occupies its OWN left-to-right second row;
      - postprocessing (decode / upscale / resize / Save Image) occupies a
        final left-to-right row, NEVER reversed;
      - Save Image is rightmost across ALL functional nodes;
      - multi-source/auxiliary nodes sit beside the stage they feed.

    Nodes are arranged by their semantic function, *not* arbitrarily wrapped
    after a fixed rank. We accept moderate width for legibility and short
    connections. This operation changes ONLY node positions.
    """
    nodes = [n for n in workflow['nodes'] if n['type'] != 'Note']
    if not nodes:
        return
    staged = any(n.get('properties', {}).get('comfythings_stage') for n in nodes)
    if staged:
        ids = set()
        def select(predicate):
            out = [n for n in nodes if n['id'] not in ids and predicate(n)]
            ids.update(n['id'] for n in out)
            return out
        role = lambda n: n.get('properties', {}).get('comfythings_stage')
        # Explicit stage tags have priority; source/decoder distinction
        # matters for a real two-pass Hires Fix pipeline.
        first_decode = select(lambda n: role(n) == 'first_decode')
        hires_resize = select(lambda n: role(n) == 'hires_resize')
        hires_encode = select(lambda n: role(n) == 'hires_encode')
        second_sample = select(lambda n: role(n) == 'hires_second_sampler')
        final_decode = select(lambda n: role(n) == 'final_decode' or n['type'] == 'VAEDecode')
        upscale = select(lambda n: role(n) == 'upscale_model')
        upscale_loader = select(lambda n: role(n) == 'upscaler_loader')
        post_resize = select(lambda n: role(n) == 'post_upscale_resize')
        saves = select(lambda n: n['type'] == 'SaveImage')

        models = select(lambda n: n['type'] in (
            'CheckpointLoaderSimple','UNETLoader','CLIPLoader','DualCLIPLoader',
            'VAELoader', 'ModelSamplingAuraFlow'))
        loras = select(lambda n: n['type'] in ('LoraLoader', 'LoraLoaderModelOnly'))
        prompts = select(lambda n: n['type'] in (
            'CLIPTextEncode','CLIPTextEncodeSDXL','ConditioningZeroOut',
            'FluxGuidance','EmptyLatentImage','EmptySD3LatentImage',
            'EmptyFlux2LatentImage'))
        sampler_setup = select(lambda n: n['type'] in (
            'KSamplerSelect','Flux2Scheduler','RandomNoise','CFGGuider'))
        samplers = select(lambda n: n['type'] in ('KSampler','SamplerCustomAdvanced'))
        # Future supported node types do not disappear or retain arbitrary
        # old positions: put them with the prompts, pending specialized layout.
        unclassified = select(lambda n: True)
        prompts.extend(unclassified)

        # Semantic, left-to-right lanes rather than depth-based wrapping.
        # Each lane may use *vertical* substeps, such as successive LoRAs or
        # Hires resize->encode. This keeps connected processing stages close.
        def width(group):
            return max((float(n['size'][0]) for n in group), default=280.)
        def height(group):
            return sum(float(n['size'][1]) for n in group) + 58 * max(0,len(group)-1)
        def column_x(groups, origin):
            result=[float(origin)]
            for group in groups[:-1]:
                result.append(result[-1]+width(group)+84)
            return result
        def draw(groups, xs, y, *, y_offsets=None):
            for col, group in enumerate(groups):
                offset=(y_offsets or {}).get(col,0)
                for n in group:
                    n['pos']=[int(xs[col]),int(y+offset)]
                    offset += float(n['size'][1])+58

        gen=[g for g in (models,loras,prompts,sampler_setup+samplers) if g]
        gx=column_x(gen,630)
        draw(gen,gx,60)
        base_bottom=60+max(height(group) for group in gen)

        hires_present=bool(first_decode or hires_resize or hires_encode or second_sample)
        if hires_present:
            hires=[g for g in (first_decode,hires_resize+hires_encode,second_sample) if g]
            hx=column_x(hires,max(gx[-1]-200,gx[0]+200))
            hy=base_bottom+155
            draw(hires,hx,hy)
            output_y=hy+max(height(group) for group in hires)+155
            output_x=hx[-1]-200
        else:
            output_y=60
            output_x=gx[-1]+width(gen[-1])+84

        if upscale or upscale_loader or post_resize:
            # A single postprocessing cluster: the upscale model loader
            # directly ABOVE its consumer, output resize BELOW the consumer.
            # All three operations share one column rather than consuming
            # three screen-wide columns. Save Image remains one step RIGHT.
            out=[final_decode,upscale_loader+upscale+post_resize,saves]
            ox=column_x(out,output_x)
            draw(out,ox,output_y)
            # Align final SaveImage with its immediate producer, not the
            # external upscale-model loader above it.
            if saves:
                final_producer=post_resize[-1] if post_resize else (upscale[-1] if upscale else None)
                if final_producer:
                    for save in saves:
                        save['pos'][1]=int(final_producer['pos'][1])
        else:
            out=[final_decode,saves]
            ox=column_x(out,output_x)
            draw(out,ox,output_y)
        # A universal physical-right rule. The Save panel is a destination,
        # not a source, regardless of how much content precedes it.
        if saves:
            max_right=max((float(n['pos'][0])+float(n['size'][0]) for n in nodes
                           if n['type']!='SaveImage'),default=0)
            for save in saves:
                if float(save['pos'][0]) <= max_right:
                    save['pos'][0]=int(max_right+85)
                max_right=float(save['pos'][0])+float(save['size'][0])
        return

    # Standard (non-multistage) workflows keep the previously GPU-validated
    # family-specific arrangement, with a universal far-right Save Image rule.
    if not any(n['type'] in ('CheckpointLoaderSimple','UNETLoader', 'DualCLIPLoader',
                           'ModelSamplingAuraFlow', 'CLIPTextEncodeSDXL') for n in nodes):
        # For unrecognized graphs only position the final output as needed;
        # never obscure or overlap existing elements.
        pass
    else:
        bytype = {}
        for n in nodes:
            bytype.setdefault(n['type'], []).append(n)
        loaders = [n for n in nodes if n['type'] in (
            'CheckpointLoaderSimple','UNETLoader','CLIPLoader','DualCLIPLoader','VAELoader')]
        loras = [n for n in nodes if n['type'] in ('LoraLoader','LoraLoaderModelOnly')]
        flow = bytype.get('ModelSamplingAuraFlow', [])
        prompts = [n for n in nodes if n['type'] in ('CLIPTextEncode','CLIPTextEncodeSDXL')]
        guidance = bytype.get('FluxGuidance', []) + bytype.get('CFGGuider', [])
        negative_zero = bytype.get('ConditioningZeroOut', [])
        latent = [n for n in nodes if n['type'] in (
            'EmptyLatentImage','EmptySD3LatentImage','EmptyFlux2LatentImage')]
        sampler_setup = (bytype.get('KSamplerSelect', []) +
                         bytype.get('Flux2Scheduler', []) + bytype.get('RandomNoise', []))
        sampler = bytype.get('KSampler', []) + bytype.get('SamplerCustomAdvanced', [])
        decoders = bytype.get('VAEDecode', [])
        saves = bytype.get('SaveImage', [])
        known = {n['id'] for group in (loaders,loras,flow,prompts,guidance,
                 negative_zero,latent,sampler_setup,sampler,decoders,saves) for n in group}
        if len(known) == len(nodes):
            columns = [loaders]
            if loras: columns.append(loras)
            columns.append(flow + prompts + latent)
            if guidance or negative_zero: columns.append(guidance + negative_zero)
            if sampler_setup: columns.append(sampler_setup)
            columns.extend([sampler,decoders,saves])
            columns = [col for col in columns if col]
            x = 40
            for column in columns:
                y = 60
                for n in column:
                    n['pos'] = [x, y]
                    y += n['size'][1] + 65
                x += max(n['size'][0] for n in column) + 75

    # Universal invariant for all workflows: Save Image to the right of
    # every functional node. Keep it where it already is when correct.
    saves = [n for n in nodes if n['type'] == 'SaveImage']
    if saves:
        others = [n for n in nodes if n['type'] != 'SaveImage']
        max_right = max((float(n['pos'][0]) + float(n['size'][0]) for n in others),
                        default=0)
        next_x = max_right + 85
        for n in saves:
            if float(n['pos'][0]) < next_x:
                n['pos'][0] = int(next_x)
            next_x = float(n['pos'][0]) + float(n['size'][0]) + 85


def _ct_polish_workflow(workflow, api, *, architecture_aware=False):
    """Polish supported workflow presentation without changing sampling."""
    for n in workflow['nodes']:
        if n['type'] != 'Note':
            # Do not apply custom explanatory titles to functional nodes. The UI
            # displays the ComfyUI native display name for the node type.
            n.pop('title', None)
            entry = api.get(str(n['id']))
            if entry is not None and isinstance(entry.get('_meta'), dict):
                entry['_meta'].pop('title', None)
            _ct_fit_prompt_node(n)
            if n['type'] == 'SaveImage':
                n['widgets_values'] = ['ComfyUI']
                if 'widgets_values_named' in n:
                    n['widgets_values_named']['filename_prefix'] = 'ComfyUI'
                if entry is not None:
                    entry['inputs']['filename_prefix'] = 'ComfyUI'
    if architecture_aware:
        _ct_layout_architecture(workflow)
    _ct_one_workflow_note(workflow)
    validate_graph(workflow, api)
    return workflow, api


# --- Optional per-clip audio sidecars ---
# WAV is 32-bit IEEE float to retain the decoded source tensor's precision.
# No external model catalogs, ffmpeg, FLAC codec or video assembly are involved.
_CT_AUDIO_PCM_RATE_CHOICES = (16000, 24000, 32000, 44100, 48000, 96000)
_CT_WAV_MAX_DATA = (1 << 32) - 256


def _ct_audio_tensor_descriptor(conn, clip, *, load_blob=True):
    """Strictly locate and sanity-check the clip's source audio tensor."""
    aid = clip['audio_id']
    if not aid:
        return None
    if not _ct_math.isfinite(clip['fps']) or clip['fps'] <= 0:
        raise CTError(f'clip {clip["id"]}: invalid FPS for audio rate inference')
    if clip['count'] < 2:
        raise CTError(f'clip {clip["id"]}: cannot determine audio sample rate from one video frame')
    if load_blob:
        row = conn.execute('SELECT format, datatype, dim, length(data), data FROM tensors WHERE name=?',
                           ('audio_' + str(aid),)).fetchone()
    else:
        row = conn.execute('SELECT format, datatype, dim, length(data), NULL FROM tensors WHERE name=?',
                           ('audio_' + str(aid),)).fetchone()
    if row is None:
        raise CTError(f'clip {clip["id"]} references missing audio tensor {aid}')
    format_code, dtype_code, dim, encoded_length, encoded = row
    if format_code != 1 or dtype_code != 16384:
        raise CTError('unsupported Draw Things audio tensor encoding '
                      f'(format={format_code}, datatype={dtype_code}) for clip {clip["id"]}')
    if not isinstance(dim, bytes) or len(dim) != 48:
        raise CTError(f'clip {clip["id"]} has malformed audio tensor dimensions')
    dims = _ct_struct.unpack('<12i', dim)
    channels, samples = dims[:2]
    if any(dims[2:]) or channels not in (1, 2) or not 0 < samples <= 100_000_000:
        raise CTError(f'clip {clip["id"]} unsupported audio tensor dimensions: {dims[:4]}')
    if not encoded_length or encoded_length < 16 or (load_blob and not encoded):
        raise CTError(f'clip {clip["id"]} has empty audio FPZIP data')
    if channels * samples * 4 > _CT_WAV_MAX_DATA:
        raise CTError(f'clip {clip["id"]} audio would exceed the WAV RIFF size limit')
    video_seconds_minus1 = max(0., (clip['count'] - 1) / clip['fps'])
    video_seconds_full = clip['count'] / clip['fps']
    comparisons = []
    for rate in _CT_AUDIO_PCM_RATE_CHOICES:
        dur = samples / rate
        difference = min(abs(dur - video_seconds_minus1), abs(dur - video_seconds_full))
        comparisons.append((difference, rate))
    comparisons.sort()
    difference, rate = comparisons[0]
    if (difference > max(.025, min(.05, video_seconds_full * .01)) or
            (len(comparisons) > 1 and comparisons[1][0] - difference < .02)):
        raise CTError(f'clip {clip["id"]}: sample rate not reliably recoverable '
                      f'({samples} samples, {clip["count"]} frames, {clip["fps"]} FPS)')
    return {'id': aid, 'channels': channels, 'samples': samples, 'rate': rate,
            'encoded': encoded,
            'encoded_sha256': hashlib.sha256(encoded).hexdigest() if encoded is not None else None,
            'rate_inferred': True, 'duration_s': samples / rate}


def _ct_audio_samples(desc):
    try:
        fpzip = _ct_fpzip()
        np = _ct_np()
    except ImportError as exc:
        raise CTError('audio extraction requires: python3 -m pip install numpy fpzip') from exc
    try:
        uncompressed = fpzip.decompress(desc['encoded'], order='C')
    except Exception as exc:
        raise CTError('audio FPZIP decode failed: ' + str(exc)) from exc
    samples = np.asarray(uncompressed)
    non_singleton = tuple(d for d in samples.shape if d != 1)
    expected = (desc['channels'], desc['samples'])
    expected_ns = tuple(d for d in expected if d != 1)
    if (samples.size != desc['channels'] * desc['samples'] or
            non_singleton not in (expected_ns, (desc['channels'] * desc['samples'],))):
        raise CTError('audio FPZIP shape/size differs from source tensor dimensions')
    if samples.dtype.kind != 'f' or samples.dtype.itemsize not in (4, 8):
        raise CTError('decoded audio tensor is not floating-point')
    samples = samples.reshape(expected).astype('<f4', copy=False)
    if not np.isfinite(samples).all():
        raise CTError('decoded audio tensor contains non-finite samples')
    return samples


def _ct_wav_chunks(desc, channel_samples, owner):
    """Yield a deterministic RIFF/WAVE 32-bit IEEE float stream in chunks."""
    np = _ct_np()
    channels, samples, rate = desc['channels'], desc['samples'], desc['rate']
    provenance = json_text(owner).encode('utf-8')
    if len(provenance) > 64_000:
        raise CTError('oversized WAV provenance')
    def chunk(tag, payload):
        return tag + _ct_struct.pack('<I', len(payload)) + payload + (b'\x00' if len(payload) % 2 else b'')
    # 18-byte WAVEFORMATEX fmt chunk (cbSize=0) per Microsoft spec for IEEE float.
    fmt = chunk(b'fmt ', _ct_struct.pack('<HHIIHHH', 3, channels, rate, rate * channels * 4, channels * 4, 32, 0))
    fact = chunk(b'fact', _ct_struct.pack('<I', samples))
    ident = chunk(b'CTID', provenance)
    data_len = channels * samples * 4
    header_len = 12 + len(fmt) + len(fact) + len(ident) + 8
    if header_len + data_len - 8 >= (1 << 32):
        raise CTError('RIFF output exceeds 4 GiB')
    yield b'RIFF' + _ct_struct.pack('<I', header_len + data_len - 8) + b'WAVE'
    yield fmt
    yield fact
    yield ident
    yield b'data' + _ct_struct.pack('<I', data_len)
    for first in range(0, samples, 65536):
        last = min(samples, first + 65536)
        yield np.ascontiguousarray(channel_samples[:, first:last].T, dtype='<f4').tobytes(order='C')


def _ct_wav_owner(path):
    """Find CTID provenance without interpreting or loading the audio body."""
    try:
        with path.open('rb') as f:
            head = f.read(12)
            if len(head) != 12 or head[:4] != b'RIFF' or head[8:] != b'WAVE':
                return None
            while True:
                hdr = f.read(8)
                if len(hdr) != 8:
                    return None
                name, sz = hdr[:4], _ct_struct.unpack('<I', hdr[4:])[0]
                if name == b'CTID' and sz <= 64_000:
                    return json.loads(f.read(sz).decode('utf-8'))
                if name == b'data':
                    return None
                f.seek(sz + (sz & 1), 1)
    except (ValueError, TypeError, OSError, UnicodeError, json.JSONDecodeError):
        return None


def _ct_wave_matches(path, desc, audio_data, owner):
    """Deep verification: byte-for-byte comparison of all WAV headers and samples."""
    if _ct_wav_owner(path)!=owner:
        return False
    try:
        with path.open('rb') as f:
            for part in _ct_wav_chunks(desc,audio_data,owner):
                if f.read(len(part))!=part:
                    return False
            return not f.read(1)
    except OSError:
        return False


def _ct_export_audio(conn,clip,folder,dbname,first_wall_clock_us,*,dry_run=False,no_birthtime=False):
    """Once per clip, export/resume/repair a lossless stereo WAV safely."""
    if not clip['audio_id']:
        return 'no-audio'
    desc = _ct_audio_tensor_descriptor(conn, clip, load_blob=not dry_run)
    if dry_run:
        return 'planned'
    owner={'source':'ComfyThings Draw Things clip audio', 'database_name':dbname,
           'clip_id':clip['id'],'clip_audio_tensor_id':desc['id'],
           'source_fpzip_sha256':desc['encoded_sha256'],
           'sample_rate_hz':desc['rate'],'sample_rate_inferred':True,
           'channels':desc['channels'],'samples_per_channel':desc['samples'],
           'fps':clip['fps'],'frame_count':clip['count']}
    wav=folder/(folder.name+'.wav')
    legacy=folder/'audio.wav'
    if wav.is_symlink():
        raise CTError(f'clip {clip["id"]}: refusing to follow symlink WAV at {wav}')
    folder.mkdir(parents=True,exist_ok=True)
    audio_data=_ct_audio_samples(desc)
    if wav.exists() and _ct_wave_matches(wav,desc,audio_data,owner):
        if legacy != wav and legacy.is_file() and not legacy.is_symlink():
            if _ct_wave_matches(legacy,desc,audio_data,owner):
                legacy.unlink()
            else:
                raise CTError('unrelated/changed legacy audio.wav alongside valid WAV; refusing removal')
        return 'verified'
    if legacy != wav and (legacy.exists() or legacy.is_symlink()) and not wav.exists():
        if legacy.is_symlink() or not _ct_wave_matches(legacy,desc,audio_data,owner):
            raise CTError('legacy audio.wav is unrelated or damaged; refusing migration')
        _ct_link_or_copy_exclusive(legacy, wav)
        legacy.unlink()
        return 'verified'
    if wav.exists() and _ct_wav_owner(wav)!=owner:
        raise CTError(f'clip {clip["id"]}: unrelated or unverifiable named WAV occupies {wav}; '
                      'refusing overwrite')
    repairing=wav.exists()
    fd,raw=tempfile.mkstemp(prefix='.comfythings-',suffix='.ctpart',dir=str(folder))
    tmp=_ct_Path(raw)
    try:
        written_hash = hashlib.sha256()
        written_size = 0
        with _ct_os.fdopen(fd,'wb') as out:
            fd=-1
            for part in _ct_wav_chunks(desc,audio_data,owner):
                out.write(part)
                written_hash.update(part)
                written_size += len(part)
            out.flush();_ct_os.fsync(out.fileno())
        # Verify written bytes in one sequential read pass via SHA-256.
        verify_hash = hashlib.sha256()
        verify_size = 0
        with tmp.open('rb') as check:
            while True:
                buf = check.read(1024 * 1024)
                if not buf:
                    break
                verify_hash.update(buf)
                verify_size += len(buf)
        if verify_size != written_size or verify_hash.digest() != written_hash.digest():
            raise CTError('generated audio WAV failed verification before publication')
        try:
            _ct_set_created_time(tmp,first_wall_clock_us,set_birthtime=(
                _ct_sys.platform=='darwin' and not no_birthtime))
        except OSError as exc:
            print('    WARNING: audio timestamp update failed: '+str(exc),file=_ct_sys.stderr)
        if repairing and _ct_wav_owner(wav)!=owner:
            raise CTError('audio sidecar ownership changed during repair')
        _ct_publish_temp(tmp,wav,repair=repairing)
        return 'repaired' if repairing else 'saved'
    finally:
        if fd>=0:
            _ct_os.close(fd)
        tmp.unlink(missing_ok=True)



# --- Atomic video encoding and export ---
# An FFmpeg executable and ffprobe are required ONLY when encoding/verifying MP4.
# No custom ComfyUI video nodes, original model assets, or retained intermediate
# PNG/WAV files are required in MP4-only mode.
import subprocess as _ct_subprocess
import tempfile as _ct_tempfile

_CT_MP4_NAME = 'video.mp4'
_CT_MP4_SOURCE = 'ComfyThings Draw Things clip MP4'

_CT_VIDEO_QUALITIES = ('default', 'high', 'professional', 'lossless')


def _ct_filename_prefix(value):
    """Reject unsafe/ambiguous cross-platform file and directory stems."""
    if (not isinstance(value, str) or not value or len(value) > 80 or
            value != value.strip() or value in ('.', '..') or
            value[-1] in ' .' or any(ord(c) < 32 or ord(c) == 127 for c in value) or
            any(c in '/\\\\:*?"<>|' for c in value) or
            not _ct_re.fullmatch(r'[\w -]+', value, flags=_ct_re.UNICODE) or
            value.casefold() in {'con', 'prn', 'aux', 'nul',
                                 *(f'com{n}' for n in range(1, 10)),
                                 *(f'lpt{n}' for n in range(1, 10))}):
        raise ValueError('prefix must be 1–80 characters using letters, digits, '
                         'spaces, underscores or hyphens; no trailing space, '
                         'reserved device name, path or special characters')
    return value


_CT_VIDEO_EXTENSIONS = frozenset(('.mp4', '.mov', '.mkv', '.webm'))
_CT_WORKFLOW_TAGS = ('workflow', 'prompt')
_CT_SOURCE_TAGS = ('comfythings_source', 'comfythings_source_sha256')
_CT_SOURCE_FORMAT = 'comfythings.video.source'
_CT_SOURCE_VERSION = 1
_CT_SOURCE_SIZE_LIMIT = 64 * 1024 * 1024


def _ct_video_source_fields(xmp, history_b64, clip_b64, provenance=None):
    """Store lossless, versioned source records in separate container tags.

    XMP is the reconstructed Draw Things XMP written by ComfyThings; the two
    FlatBuffers are preserved verbatim. The workflow/prompt tags are separate.
    """
    if not isinstance(xmp, str) or not xmp:
        raise CTError('video source XMP is absent')
    if not isinstance(history_b64, str) or not isinstance(clip_b64, str):
        raise CTError('video source FlatBuffer metadata is absent')
    try:
        history = _ct_base64.b64decode(history_b64, validate=True)
        clip = _ct_base64.b64decode(clip_b64, validate=True)
    except (ValueError, _ct_binascii.Error) as exc:
        raise CTError('video source FlatBuffer metadata is malformed') from exc
    if not history or not clip:
        raise CTError('video source FlatBuffer metadata is empty')
    if provenance is not None and not isinstance(provenance, dict):
        raise CTError('video source provenance must be a JSON object')
    record = {
        'format': _CT_SOURCE_FORMAT, 'format_version': _CT_SOURCE_VERSION,
        'drawthings_xmp': xmp,
        'history_flatbuffer_b64': history_b64,
        'clip_flatbuffer_b64': clip_b64,
    }
    if provenance is not None:
        record['comfythings_provenance'] = provenance
    raw = json_text(record).encode('utf-8')
    if len(raw) > _CT_SOURCE_SIZE_LIMIT:
        raise CTError('video source metadata exceeds the supported size limit')
    digest = hashlib.sha256(raw).hexdigest()
    packed = _ct_zlib.compress(raw, 9)
    encoded = 'zlib64:v1:' + _ct_base64.b64encode(packed).decode('ascii')
    if len(encoded.encode('utf-8')) > 90_000:
        raise CTError('compressed video source metadata exceeds safe FFmpeg tag size')
    return dict(comfythings_source=encoded, comfythings_source_sha256=digest)


def _ct_video_source_from_png(scan):
    """Preserve the original source-bearing PNG text without touching pixels."""
    source_keys = ('XML:com.adobe.xmp', 'ComfyThings:history_flatbuffers_b64',
                   'ComfyThings:clip_flatbuffers_b64')
    values = []
    for name in source_keys:
        matches = scan['texts'].get(name, [])
        if len(matches) != 1:
            raise CTError('workflow PNG is missing a unique source metadata field: ' + name)
        values.append(matches[0])
    provenance = scan['texts'].get('ComfyThings:provenance', [])
    if len(provenance) > 1:
        raise CTError('workflow PNG has ambiguous source provenance')
    try:
        parsed = json.loads(provenance[0]) if provenance else None
    except (ValueError, TypeError) as exc:
        raise CTError('workflow PNG source provenance is invalid JSON') from exc
    return _ct_video_source_fields(*values, provenance=parsed)


def _ct_video_source_from_database(first_row, clip, meta, database_name):
    """Get the same first-frame source records directly from SQLite history."""
    wall_us, lineage, logical, wall_unit, raw_history, _history = first_row
    provenance = {
        'source': 'Draw Things SQLite project history',
        'database_name': database_name,
        'lineage': lineage, 'logical': logical,
        'wall_clock_unix_microseconds': wall_us,
        'wall_clock_unit': wall_unit,
        'clip_id': clip['id'],
        'clip_fps': clip['fps'],
        'frame_count': clip['count'],
    }
    return _ct_video_source_fields(
        _ct_xmp(meta), _ct_base64.b64encode(raw_history).decode('ascii'),
        _ct_base64.b64encode(clip['raw']).decode('ascii'), provenance)


def _ct_video_source_record(tags):
    """Decode and checksum-check source metadata from normalized format tags."""
    text = tags.get(_CT_SOURCE_TAGS[0])
    checksum = tags.get(_CT_SOURCE_TAGS[1])
    if text is None and checksum is None:
        return None
    if not isinstance(text, str) or not text.startswith('zlib64:v1:') or not isinstance(checksum, str):
        raise CTError('incomplete or unsupported embedded source metadata')
    try:
        compressed = _ct_base64.b64decode(text[len('zlib64:v1:'):], validate=True)
        inflater = _ct_zlib.decompressobj()
        raw = inflater.decompress(compressed, _CT_SOURCE_SIZE_LIMIT + 1)
        if (len(raw) > _CT_SOURCE_SIZE_LIMIT or inflater.unconsumed_tail
                or not inflater.eof or inflater.unused_data):
            raise CTError('embedded source metadata is truncated or oversized')
        raw += inflater.flush(_CT_SOURCE_SIZE_LIMIT + 1 - len(raw))
        if len(raw) > _CT_SOURCE_SIZE_LIMIT:
            raise CTError('embedded source metadata exceeds size limit')
        if hashlib.sha256(raw).hexdigest() != checksum.lower():
            raise CTError('embedded source metadata integrity checksum mismatch')
        record = json.loads(raw)
    except (_ct_binascii.Error, ValueError, TypeError, _ct_zlib.error) as exc:
        raise CTError('embedded source metadata cannot be decoded') from exc
    if (not isinstance(record, dict) or record.get('format') != _CT_SOURCE_FORMAT
            or record.get('format_version') != _CT_SOURCE_VERSION
            or not all(isinstance(record.get(k), str) and record[k]
                       for k in ('drawthings_xmp', 'history_flatbuffer_b64',
                                 'clip_flatbuffer_b64'))):
        raise CTError('embedded source metadata has invalid format')
    return record


def _ct_video_source_status(info, expected=None):
    """Return absent, valid, mismatch, or invalid; never silently replace data."""
    tags = _ct_video_tags(info)
    try:
        found = _ct_video_source_record(tags)
        if found is None:
            return 'absent'
        if expected is None:
            return 'valid'
        target = _ct_video_source_record(expected)
        if target is None:
            return 'mismatch'
        if found == target:
            return 'valid'
        # Compare invariant source fields so DB-exported and PNG-exported
        # provenance records remain compatible across workflow upgrades.
        invariant_keys = ('format', 'format_version', 'drawthings_xmp',
                          'history_flatbuffer_b64', 'clip_flatbuffer_b64')
        if all(found.get(k) == target.get(k) for k in invariant_keys):
            return 'valid'
        return 'mismatch'
    except (CTError, _ct_zlib.error):
        return 'invalid'


def _ct_video_metadata_complete(info, expected):
    return (_ct_video_metadata_check(info, expected) and
            (not all(k in expected for k in _CT_SOURCE_TAGS)
             or _ct_video_source_status(info, expected) == 'valid'))


def _ct_video_metadata_payload(workflow, prompt):
    """Serialize the same JSON objects stored in ComfyUI workflow PNGs."""
    if not isinstance(workflow, dict) or not isinstance(workflow.get('nodes'), list):
        raise CTError('workflow metadata must contain a ComfyUI node graph')
    if not isinstance(prompt, dict):
        raise CTError('ComfyUI prompt metadata must be a JSON object')
    try:
        validate_graph(workflow, prompt)
    except (ValueError, KeyError, TypeError, ConversionError) as exc:
        raise CTError('invalid ComfyUI workflow graph: %s' % exc) from exc
    return dict(workflow=json_text(workflow), prompt=json_text(prompt))


def _ct_video_metadata_from_png(png, *, return_original=False):
    """Read the native ComfyUI tags without modifying the source PNG.

    Optionally provide original JSON for safe replacement of an earlier
    informational-only workflow already present in an otherwise valid video.
    """
    info = scan_png(png)  # includes complete PNG chunk CRC verification
    fields = {}
    for key in _CT_WORKFLOW_TAGS:
        vals = info['texts'].get(key, [])
        if len(vals) != 1:
            raise CTError('PNG has no unique ComfyUI %s field: %s' % (key, png.name))
        try:
            fields[key] = json.loads(vals[0])
        except (TypeError, ValueError) as exc:
            raise CTError('invalid %s JSON in %s' % (key, png.name)) from exc
    original=_ct_video_metadata_payload(fields['workflow'],fields['prompt'])
    workflow,prompt=_ct_upgrade_video_workflow_metadata(info,fields['workflow'],fields['prompt'])
    if workflow is fields['workflow'] and prompt is fields['prompt']:
        upgraded = dict(original)
    else:
        upgraded=_ct_video_metadata_payload(workflow,prompt)
    upgraded.update(_ct_video_source_from_png(info))
    if return_original:
        return upgraded, info['dims'], original
    return upgraded, info['dims']



def _ct_is_informational_only_video_workflow(workflow, prompt):
    """Check graph structure, not Note prose or a filename convention."""
    nodes=workflow.get('nodes',[])
    return (isinstance(nodes,list) and bool(nodes) and
            all(isinstance(node,dict) and node.get('type')=='Note' for node in nodes)
            and isinstance(prompt,dict) and not prompt)


def _ct_clip_from_png(scan, dims):
    """Extract verified clip settings without scanning the original database."""
    values=scan['texts'].get('ComfyThings:clip_flatbuffers_b64') or []
    if len(values)!=1:
        raise CTError('source clip FlatBuffer is missing or ambiguous')
    try:
        raw=_ct_base64.b64decode(values[0],validate=True)
        table=CTFlatTable(raw)
        clip={'id':table.scalar(0,'q',0),'count':table.scalar(1,'i',0),
              'fps':table.scalar(2,'d',0.0),'width':table.scalar(3,'i',0),
              'height':table.scalar(4,'i',0),'audio_id':table.scalar(5,'q',0),
              'raw':raw}
    except (ValueError,TypeError,OverflowError,IndexError,ConversionError,CTError) as exc:
        raise CTError('source clip FlatBuffer cannot be decoded') from exc
    if (clip['id'] < 0 or not 0 < clip['count'] <= 1_000_000 or
            not _ct_math.isfinite(clip['fps']) or not 0 < clip['fps'] < 10_000 or
            (clip['width'],clip['height']) != dims):
        raise CTError('source clip metadata is invalid or does not match the PNG')
    return clip


def _ct_upgrade_video_workflow_metadata(scan, workflow, prompt):
    """Upgrade recognized historical video workflows from preserved source XMP.

    A note-only video workflow is upgraded when its model architecture
    and task have a registered template; connected graphs are not replaced.
    """
    node_types={n.get('type') for n in workflow.get('nodes',[])}
    if 'LTXAVTextEncoderLoader' in node_types and 'SaveVideo' in node_types:
        # Standardize the old LTX video output default only, not user custom
        # paths. The source PNG itself remains untouched.
        new_w=copy.deepcopy(workflow)
        new_p=copy.deepcopy(prompt)
        changed=False
        for n in new_w['nodes']:
            if n.get('type') != 'SaveVideo':
                continue
            values=n.get('widgets_values')
            if isinstance(values,list) and values and values[0]=='video/DrawThings_LTX23':
                values[0]='video/ComfyUI'; changed=True
            named=n.get('widgets_values_named')
            if isinstance(named,dict) and named.get('filename_prefix')=='video/DrawThings_LTX23':
                named['filename_prefix']='video/ComfyUI'; changed=True
            entry=new_p.get(str(n['id']),{}).get('inputs',{})
            if entry.get('filename_prefix')=='video/DrawThings_LTX23':
                entry['filename_prefix']='video/ComfyUI'; changed=True
        return (new_w,new_p) if changed else (workflow,prompt)
    if not _ct_is_informational_only_video_workflow(workflow,prompt):
        return workflow,prompt
    # The source-XMP contains structured prompts, seed and diffusion settings.
    # Never try to parse an arbitrarily reflowed Note or substitute a generated
    # output frame as the original conditioning image.
    try:
        meta=drawthings_json(scan)
    except ConversionError:
        return workflow,prompt
    spec,origin=model_spec(str(meta.get('model') or ''))
    resolution={'status':'confirmed' if spec is not None else 'unknown',
                'spec':spec or {},'family_label':_ct_dt_display_family((spec or {}).get('version','Unknown')),
                'source':origin,'reason':'Exact official model specification'}
    key=_ct_video_template_key(meta,resolution)
    if key is None:
        return workflow,prompt
    try:
        clip=_ct_clip_from_png(scan,scan['dims'])
        rebuilt,api,_=_ct_video_workflow(meta,clip,0,resolution=resolution,reconstruct=True)
        _ct_add_family_to_note(rebuilt,meta,resolution)
        rebuilt,api=_ct_polish_workflow(rebuilt,api,architecture_aware=False)
        return rebuilt,api
    except (ValueError,TypeError,ConversionError,CTError) as exc:
        raise CTError('video workflow reconstruction failed: '+str(exc)) from exc


def _ct_video_tags(info):
    return {str(k).casefold(): str(v) for k,v in
            ((info or {}).get('format', {}).get('tags') or {}).items()}


def _ct_video_metadata_check(info, expected):
    tags = _ct_video_tags(info)
    for key in _CT_WORKFLOW_TAGS:
        if key not in tags:
            return False
        try:
            if json.loads(tags[key]) != json.loads(expected[key]):
                return False
        except (TypeError, ValueError):
            return False
    return True


def _ct_video_has_any_workflow(info):
    tags = _ct_video_tags(info)
    return any(key in tags for key in _CT_WORKFLOW_TAGS)


def _ct_video_contains_informational_only_workflow(info):
    """Recognize a valid note-only ComfyUI graph embedded in a video."""
    tags=_ct_video_tags(info)
    if not all(key in tags for key in _CT_WORKFLOW_TAGS):
        return False
    try:
        return _ct_is_informational_only_video_workflow(
            json.loads(tags['workflow']), json.loads(tags['prompt']))
    except (ValueError, TypeError, AttributeError):
        return False


def _ct_video_metadata_has_connected_workflow(metadata):
    try:
        workflow=json.loads(metadata['workflow'])
        prompt=json.loads(metadata['prompt'])
        return (bool(workflow.get('links')) and bool(prompt) and
                not _ct_is_informational_only_video_workflow(workflow,prompt))
    except (KeyError,ValueError,TypeError,AttributeError):
        return False


def _ct_video_stream_signature(info):
    """Compare essential stream descriptors; remuxing is explicitly stream-copy."""
    keys = ('codec_type', 'codec_name', 'width', 'height', 'pix_fmt',
            'sample_rate', 'channels', 'channel_layout', 'bits_per_raw_sample')
    return [tuple(s.get(k) for k in keys) for s in info.get('streams', [])]


def _ct_ffmetadata_escape(value):
    """Escape a value for FFmpeg ffmetadata1 format."""
    text = str(value)
    return (text.replace('\\', '\\\\')
                .replace('=', '\\=')
                .replace(';', '\\;')
                .replace('#', '\\#')
                .replace('\r', '')
                .replace('\n', '\\\n'))


def _ct_write_ffmetadata_file(directory, entries):
    """Write key=value metadata into a private temp ffmetadata file.

    Avoids OS ARG_MAX / Windows 32 KiB CreateProcess limits and prevents
    exposing prompts or workflows in process listings.
    """
    fd, path_str = _ct_tempfile.mkstemp(prefix='.comfythings-meta-', suffix='.ffmeta', dir=str(directory))
    path = _ct_Path(path_str)
    try:
        with _ct_os.fdopen(fd, 'w', encoding='utf-8', newline='\n') as f:
            fd = -1
            f.write(';FFMETADATA1\n')
            for key, value in entries.items():
                f.write(_ct_ffmetadata_escape(key) + '=' + _ct_ffmetadata_escape(value) + '\n')
        return path
    except BaseException:
        if fd != -1:
            try:
                _ct_os.close(fd)
            except OSError:
                pass
        path.unlink(missing_ok=True)
        raise


def _ct_workflow_metadata_dict(fields):
    out = {}
    for key in _CT_WORKFLOW_TAGS + _CT_SOURCE_TAGS:
        if key in fields:
            out[key] = fields[key]
    return out


_CT_SKIP_XATTRS = frozenset((
    'com.apple.provenance', 'com.apple.macl', 'com.apple.decmpfs', 'security.selinux',
))


def _ct_video_remux_workflow(video, metadata, ffmpeg, probe, *, dry_run=False,
                            original_metadata=None, no_birthtime=False, before_info=None):
    """Add metadata atomically with -c copy, preserving all media streams."""
    video = _ct_Path(video)
    if video.suffix.casefold() not in _CT_VIDEO_EXTENSIONS or video.is_symlink() or not video.is_file():
        raise CTError('video is missing, unsupported or is a symbolic link: ' + str(video))
    before = before_info if before_info is not None else _ct_ffprobe(video, probe)
    if not before or not before.get('streams'):
        raise CTError('unable to inspect existing video: ' + str(video))
    source_expected = all(k in metadata for k in _CT_SOURCE_TAGS)
    source_state = _ct_video_source_status(before, metadata if source_expected else None)
    if source_state in ('invalid', 'mismatch'):
        return 'existing-source'
    has_workflow = _ct_video_has_any_workflow(before)
    same_workflow = has_workflow and _ct_video_metadata_check(before, metadata)
    if has_workflow and not same_workflow:
        if not (original_metadata is not None and
                _ct_video_metadata_check(before, original_metadata) and
                _ct_video_contains_informational_only_workflow(before) and
                _ct_video_metadata_has_connected_workflow(metadata)):
            if not (original_metadata is None and
                    _ct_video_contains_informational_only_workflow(before) and
                    _ct_video_metadata_has_connected_workflow(metadata)):
                return 'existing-workflow'
    if same_workflow and (not source_expected or source_state == 'valid'):
        return 'verified'
    source_only = same_workflow and source_expected and source_state == 'absent'
    upgraded = has_workflow and not same_workflow
    if dry_run:
        return 'planned-source' if source_only else 'planned-upgrade' if upgraded else 'planned'
    original = video.stat()
    fd, temp_name = _ct_tempfile.mkstemp(prefix='.comfythings-workflow-',
                                        suffix=video.suffix, dir=str(video.parent))
    _ct_os.close(fd)
    temp = _ct_Path(temp_name)
    meta_file = None
    try:
        meta_entries = _ct_workflow_metadata_dict(metadata)
        meta_file = _ct_write_ffmetadata_file(video.parent, meta_entries)
        command = [ffmpeg, '-hide_banner', '-nostdin', '-loglevel', 'error', '-y',
                   '-i', str(video.resolve()), '-f', 'ffmetadata', '-i', str(meta_file),
                   '-map', '0', '-map_metadata', '0', '-map_metadata', '1',
                   '-map_chapters', '0', '-c', 'copy']
        if video.suffix.casefold() in ('.mp4', '.mov'):
            command += ['-movflags', '+faststart+use_metadata_tags']
        command += ['-f', 'matroska' if video.suffix.casefold() == '.mkv'
                    else video.suffix[1:].lower(), str(temp)]
        result = _ct_subprocess.run(command, stdout=_ct_subprocess.DEVNULL,
                                    stderr=_ct_subprocess.PIPE, timeout=3600)
        if result.returncode:
            raise CTError('stream-copy metadata update failed: ' +
                          result.stderr.decode('utf-8', 'replace')[-1200:])
        after = _ct_ffprobe(temp, probe)
        if not after or not _ct_video_metadata_complete(after, metadata):
            raise CTError('new video failed workflow or source-metadata integrity verification')
        if _ct_video_stream_signature(before) != _ct_video_stream_signature(after):
            raise CTError('video/audio stream structure changed; original retained')
        previous_tags = _ct_video_tags(before)
        new_tags = _ct_video_tags(after)
        muxer_tags = frozenset(('encoder', 'major_brand', 'minor_version',
                                'compatible_brands'))
        differing = sorted(k for k, value in previous_tags.items()
                           if k not in (_CT_WORKFLOW_TAGS + _CT_SOURCE_TAGS) and k not in muxer_tags
                           and new_tags.get(k) != value)
        if differing:
            raise CTError('existing container metadata changed in field(s): '
                          + ', '.join(differing[:12])
                          + (' (and more)' if len(differing) > 12 else '')
                          + '; original retained')
        _ct_shutil.copystat(video, temp, follow_symlinks=False)
        if hasattr(_ct_os, 'listxattr'):
            try:
                attrs = _ct_os.listxattr(video, follow_symlinks=False)
            except (OSError, TypeError):
                attrs = []
            for attr in attrs:
                if attr in _CT_SKIP_XATTRS:
                    continue
                try:
                    val = _ct_os.getxattr(video, attr, follow_symlinks=False)
                    _ct_os.setxattr(temp, attr, val, follow_symlinks=False)
                except OSError as exc:
                    if exc.errno not in (getattr(_ct_errno, 'EPERM', -1),
                                         getattr(_ct_errno, 'ENOTSUP', -1),
                                         getattr(_ct_errno, 'EOPNOTSUPP', -1)):
                        raise
        if not no_birthtime and _ct_sys.platform == 'darwin':
            created_ns = getattr(original, 'st_birthtime_ns', None)
            if created_ns is None and hasattr(original, 'st_birthtime'):
                created_ns = int(round(original.st_birthtime * 1_000_000_000))
            if created_ns is None:
                raise CTError('cannot preserve macOS Date Created; original retained')
            _ct_set_created_time(temp, created_ns // 1000, set_birthtime=True)
        elif not no_birthtime and _ct_os.name == 'nt':
            try:
                orig_times = _native_times(video)
                _native_times(temp, orig_times)
            except OSError:
                pass
        _ct_os.utime(temp, ns=(original.st_atime_ns, original.st_mtime_ns))
        current = video.stat()
        if (current.st_dev, current.st_ino, current.st_size, current.st_mtime_ns) != (
                original.st_dev, original.st_ino, original.st_size, original.st_mtime_ns):
            raise CTError('video was modified while updating metadata; refusing replacement')
        _ct_os.replace(temp, video)
        return 'source-added' if source_only else 'workflow-upgraded' if upgraded else 'embedded'
    finally:
        if meta_file is not None:
            meta_file.unlink(missing_ok=True)
        temp.unlink(missing_ok=True)


def _ct_video_workflow_candidates(video):
    """Exact basename matches only; prefers *_workflow.png over frame 1."""
    stem = video.stem
    names = (stem + '_workflow.png', stem + '.png', stem + '_000001.png')
    places = (video.parent / stem, video.parent)
    return [folder / name for folder in places for name in names]


def _ct_reintegrate_existing_video_workflows(target, *, recursive=False,
                                             dry_run=False, verbose=False,
                                             no_birthtime=False):
    """Embed workflow and preserved source records into videos or a directory."""
    root = _ct_Path(target)
    single_file = root.suffix.casefold() in _CT_VIDEO_EXTENSIONS and (
        root.is_file() or root.is_symlink())
    if single_file:
        videos = [root]
        root = root.parent
    elif root.is_dir() and not root.is_symlink():
        iterator = root.rglob('*') if recursive else root.iterdir()
        videos = sorted((f for f in iterator
                         if not f.name.startswith('.comfythings-')
                         and f.suffix.casefold() in _CT_VIDEO_EXTENSIONS
                         and (f.is_file() or f.is_symlink())),
                        key=lambda p: str(p).casefold())
    else:
        raise CTError('expected an existing video file or directory: ' + str(target))

    ffmpeg = _ct_shutil.which('ffmpeg')
    probe = _ct_shutil.which('ffprobe')
    if not ffmpeg or not probe:
        raise CTError('existing-video workflow embedding requires ffmpeg and ffprobe on PATH')

    total = len(videos)
    updated = skipped = could_not = eligible = 0
    hard_failures = 0
    not_updated = []
    print('Existing video workflow metadata: %s video(s)%s' % (
          total, ' [dry run]' if dry_run else ''), flush=True)

    def add_not_updated(path, reason, *, is_skip=False, hard_failure=False):
        nonlocal skipped, could_not, hard_failures
        not_updated.append((str(path.relative_to(root)), reason))
        if is_skip:
            skipped += 1
        else:
            could_not += 1
            if hard_failure:
                hard_failures += 1

    for n, video in enumerate(videos, 1):
        label = '[%d/%d] %s' % (n, total, video.relative_to(root))
        if video.is_symlink():
            add_not_updated(video, 'Video is a symbolic link; not modified.',
                            hard_failure=True)
            continue
        try:
            before = _ct_ffprobe(video, probe)
            if not before:
                raise CTError('ffprobe could not read the video')
            already_has_workflow=_ct_video_has_any_workflow(before)
            existing_source_status = _ct_video_source_status(before)
            if existing_source_status == 'invalid':
                add_not_updated(video, 'Existing source metadata failed integrity verification; original retained.',
                                hard_failure=True)
                continue
            if (already_has_workflow and existing_source_status == 'valid' and
                    not _ct_video_contains_informational_only_workflow(before)):
                add_not_updated(video, 'Already contains workflow and source metadata.',
                                is_skip=True)
                continue
            candidates = [f for f in _ct_video_workflow_candidates(video)
                          if f.is_file() and not f.is_symlink()]
            if not candidates:
                add_not_updated(video, 'No matching workflow PNG found.')
                continue
            if len(candidates) != 1:
                add_not_updated(video, 'Multiple matching workflow PNG files found.',
                                hard_failure=True)
                continue
            png = candidates[0]
            try:
                metadata,png_dims,original_png_metadata = _ct_video_metadata_from_png(
                    png,return_original=True)
            except (OSError, ValueError, ConversionError, CTError) as exc:
                reason = ('Unable to reconstruct workflow from PNG.'
                          if 'workflow reconstruction failed' in str(exc)
                          else 'Workflow PNG contains invalid ComfyUI metadata.')
                if verbose:
                    reason += ' (' + ' '.join(str(exc).split())[:240] + ')'
                add_not_updated(video, reason, hard_failure=True)
                continue
            if already_has_workflow:
                if not (_ct_video_metadata_check(before, original_png_metadata) or
                        _ct_video_metadata_check(before, metadata)):
                    add_not_updated(video,
                        'Existing workflow differs from matching PNG; original retained.',
                        is_skip=True)
                    continue
                if (_ct_video_contains_informational_only_workflow(before) and
                        not _ct_video_metadata_has_connected_workflow(metadata) and
                        existing_source_status == 'valid'):
                    add_not_updated(video,
                        'Existing informational workflow has no supported reconstruction.',
                        is_skip=True)
                    continue
            video_stream = next((s for s in before.get('streams', [])
                                 if s.get('codec_type') == 'video'), None)
            if video_stream is None:
                raise CTError('video has no video stream')
            actual = (int(video_stream.get('width', 0)), int(video_stream.get('height', 0)))
            # H.264 and VP9 may pad odd dimensions by a single pixel.
            if any(d < p or d > p + 1 for d, p in zip(actual, png_dims)):
                add_not_updated(video, 'Video and workflow PNG dimensions do not match.',
                                hard_failure=True)
                continue
            result = _ct_video_remux_workflow(
                video, metadata, ffmpeg, probe, dry_run=dry_run,
                original_metadata=original_png_metadata if already_has_workflow else None,
                no_birthtime=no_birthtime, before_info=before)
            if result in ('embedded', 'workflow-upgraded', 'source-added'):
                updated += 1
                if result == 'source-added':
                    message = 'Source metadata embedded'
                elif result == 'workflow-upgraded':
                    message = 'Workflow upgraded and source metadata embedded'
                else:
                    message = 'Workflow and source metadata embedded'
                print(label + ' - ' + message + ' from ' + png.name + '.')
            elif result in ('planned', 'planned-upgrade', 'planned-source'):
                eligible += 1
                message = ('Source metadata can be embedded' if result == 'planned-source'
                           else 'Workflow can be upgraded and source metadata embedded'
                           if result == 'planned-upgrade'
                           else 'Workflow and source metadata can be embedded')
                print(label + ' - ' + message + ' from ' + png.name + '.')
            elif result in ('verified', 'existing-workflow', 'existing-source'):
                reason = ('Existing source metadata differs from matching PNG; original retained.'
                          if result == 'existing-source' else
                          'Existing workflow differs from matching PNG; original retained.'
                          if result == 'existing-workflow' else
                          'Already contains workflow and source metadata.')
                add_not_updated(video, reason, is_skip=True)
            else:
                raise CTError('unexpected metadata update result: ' + str(result))
        except Exception as exc:
            detail = ' '.join(str(exc).split())[:240]
            add_not_updated(video, 'Unable to embed workflow: ' + detail,
                            hard_failure=True)

    print('\nVideos not updated:')
    if not_updated:
        for i, (name, reason) in enumerate(not_updated, 1):
            print('[%d/%d] %s - %s' % (i, len(not_updated), name, reason))
    else:
        print('None.')

    print('\nSummary:')
    summary = [('Videos examined', total), ('Updated', updated),
               ('Skipped', skipped), ("Couldn't update", could_not)]
    if dry_run:
        summary.append(('Would update', eligible))
    label_width = max(len(label) for label, _ in summary) + 1
    for label, count in summary:
        print('- %-*s  %d' % (label_width, label + ':', count))
    # A missing PNG is an expected inventory condition; preserve the previous
    # command exit behavior in which missing matches alone are not fatal.
    return 1 if hard_failures else 0


def _ct_video_profile(video_format='mp4', video_quality='default'):
    """Container-aware profiles; the standard profile preserves default encoding."""
    if video_quality == 'default':
        if video_format == 'webm':
            return dict(encoder='libvpx-vp9', codec='vp9', audio='libopus',
                        audio_codec='opus', pixel='yuv420p', input_bits=8,
                        padded=True, crf='28', profile='libvpx-vp9-crf28-yuv420p-opus192k-v1')
        return dict(encoder='libx264', codec='h264', audio='aac',
                    audio_codec='aac', pixel='yuv420p', input_bits=8,
                    padded=True, crf='18', profile='libx264-crf18-yuv420p-aac192k-v1')
    if video_format == 'webm':
        raise CTError('video quality %s is not supported in WebM; use --video-format mp4, mov or mkv' % video_quality)
    if video_quality == 'high':
        return dict(encoder='libx264', codec='h264', audio='aac',
                    audio_codec='aac', pixel='yuv420p', input_bits=8,
                    padded=True, crf='14', profile='libx264-crf14-yuv420p-aac192k-v1')
    if video_quality == 'professional':
        return dict(encoder='libx265', codec='hevc', audio='aac',
                    audio_codec='aac', pixel='yuv420p10le', input_bits=16,
                    padded=True, crf='18', profile='libx265-crf18-yuv420p10le-aac192k-v1')
    if video_quality == 'lossless':
        if video_format != 'mkv':
            raise CTError('lossless video requires Matroska: use --video-format mkv')
        return dict(encoder='ffv1', codec='ffv1', audio='pcm_f32le',
                    audio_codec='pcm_f32le', pixel='gbrp16le', input_bits=16,
                    padded=False, crf=None, profile='ffv1-gbrp16le-pcmf32-lossless-v1')
    raise CTError('unrecognized video quality: '+str(video_quality))


def _ct_apply_filename_prefix(workflow, api, prefix):
    """Change generated ComfyUI SaveImage/SaveVideo filename-prefix inputs only.

    Provenance, model checkpoint names, user prompts and DT settings are NOT
    rewritten. Call after graph polishing, before workflow fingerprinting.
    """
    if prefix == 'DrawThings':
        return workflow, api
    def transformed(v):
        if not isinstance(v,str):
            return v
        # ComfyUI video saves can use a directory prefix before basename.
        if v == 'video/ComfyUI':
            return 'video/' + prefix
        for starter in ('DrawThings_', 'video/DrawThings_'):
            if v.startswith(starter):
                return ('video/' if starter.startswith('video/') else '') + prefix + '_' + v[len(starter):]
        return v
    for n in workflow.get('nodes', []):
        if n.get('type') not in ('SaveImage','SaveVideo'):
            continue
        w=n.get('widgets_values_named')
        if isinstance(w,dict) and 'filename_prefix' in w:
            w['filename_prefix']=transformed(w['filename_prefix'])
        w=n.get('widgets_values')
        if isinstance(w,list):
            n['widgets_values']=[transformed(v) for v in w]
    for n in api.values():
        if not isinstance(n,dict) or n.get('class_type') not in ('SaveImage','SaveVideo'):
            continue
        ins=n.get('inputs')
        if isinstance(ins,dict) and 'filename_prefix' in ins:
            ins['filename_prefix']=transformed(ins['filename_prefix'])
    return workflow, api



def _ct_ffmpeg_tools(video_format="mp4", video_quality="default"):
    """Preflight MP4 executables before any files or output folders are made."""
    encoder = _ct_shutil.which('ffmpeg')
    probe = _ct_shutil.which('ffprobe')
    if not encoder or not probe:
        missing=', '.join(name for name,present in (('ffmpeg',encoder),('ffprobe',probe)) if not present)
        raise CTError('MP4 export requires FFmpeg and ffprobe; missing from PATH: %s. '
                      'macOS: brew install ffmpeg (provides both executables); '
                      'Windows: install complete FFmpeg binaries and add bin to PATH. '
                      'For PNG/WAV-only exports, use --no-videos.' % missing)
    for title, executable in (('FFmpeg', encoder), ('ffprobe', probe)):
        try:
            result = _ct_subprocess.run([executable, '-version'],
                     stdout=_ct_subprocess.DEVNULL, stderr=_ct_subprocess.DEVNULL,
                     timeout=10, check=False)
        except (OSError, _ct_subprocess.TimeoutExpired) as exc:
            raise CTError('MP4 mode requires a working %s executable: %s. macOS: brew install ffmpeg (provides ffmpeg + ffprobe)' % (title, exc)) from exc
        if result.returncode:
            raise CTError('MP4 mode requires a working %s executable (version check failed). macOS: brew install ffmpeg (provides both tools)' % title)
    spec = _ct_video_profile(video_format, video_quality)
    required = [spec['encoder'], spec['audio']]
    try:
        result = _ct_subprocess.run([encoder, '-hide_banner', '-encoders'],
                                    stdout=_ct_subprocess.PIPE, stderr=_ct_subprocess.PIPE,
                                    timeout=20, check=False)
    except (OSError, _ct_subprocess.TimeoutExpired) as exc:
        raise CTError('FFmpeg could not list available encoders: %s' % exc) from exc
    if result.returncode:
        raise CTError('FFmpeg could not list available encoders')
    names = result.stdout.decode('utf-8', 'replace')
    for codec in required:
        if not _ct_re.search(r'(?m)^\s*[VASFD.]{6}\s+' + _ct_re.escape(codec) + r'\s', names):
            raise CTError('%s output requires the FFmpeg %s encoder; macOS: brew install ffmpeg' % (video_format.upper(), codec))
    return encoder, probe


def _ct_ffprobe(path, exe=None, *, count=False):
    exe = exe or _ct_shutil.which('ffprobe')
    if not exe:
        return None
    resolved = str(_ct_Path(path).resolve())
    cmd = [exe, '-v', 'error']
    if count:
        cmd.append('-count_frames')
    cmd += ['-show_streams', '-show_format', '-of', 'json', resolved]
    try:
        result = _ct_subprocess.run(cmd, stdout=_ct_subprocess.PIPE,
                                    stderr=_ct_subprocess.PIPE, timeout=1800,
                                    check=False)
        if result.returncode or len(result.stdout) > 4_000_000:
            return None
        return json.loads(result.stdout.decode('utf-8'))
    except (OSError, _ct_subprocess.TimeoutExpired, ValueError, UnicodeError):
        return None


def _ct_mp4_owner_from_info(info):
    if not info:
        return None
    tags = info.get('format', {}).get('tags', {})
    comment = next((v for k, v in tags.items() if k.casefold() == 'comment'), '')
    if not comment.startswith('ComfyThingsMP4:'):
        return None
    try:
        owner = json.loads(comment[len('ComfyThingsMP4:'):])
        return owner if isinstance(owner, dict) and owner.get('source') == _CT_MP4_SOURCE else None
    except (ValueError, TypeError, AttributeError):
        return None


def _ct_mp4_owner(path, probe=None):
    return _ct_mp4_owner_from_info(_ct_ffprobe(path, probe))


def _ct_mp4_plan_fingerprint(clip, rows, index, desc):
    """Identify the exact stored clip and frame-history selection, not UI version.

    This signature catches changed/edited frame histories or switched audio.
    The original FPZIP tensor bytes are not altered or permanently re-encoded.
    """
    digest = hashlib.sha256(b'ComfyThings-MP4-inputs-v1\0')
    digest.update(clip['raw'])
    for row in rows:
        _, lineage, logical, _, blob, h = row
        tensor = index.get((lineage, logical))
        if tensor is None or isinstance(tensor, Exception):
            raise CTError('clip %s: generated frame has no valid tensor' % clip['id'])
        tensor_id, width, height = tensor
        if (width, height) != (clip['width'], clip['height']):
            raise CTError('clip %s: history frame dimensions differ from clip' % clip['id'])
        digest.update(_ct_struct.pack('<qqqq', h['index_in_a_clip'], lineage,
                                      logical, tensor_id))
        digest.update(hashlib.sha256(blob).digest())
    if desc:
        digest.update(bytes.fromhex(desc['encoded_sha256']))
        digest.update(str(desc['rate']).encode('ascii'))
    return digest.hexdigest()


def _ct_mp4_owner_equivalent(stored, expected):
    """Respect compatible existing MP4 provenance without re-encoding.

    Earlier builds recorded all exact clip lineage and encoding properties,
    but lacked the redundant container name. Only MP4 is eligible for this
    narrow backwards-compatible comparison.
    """
    if not isinstance(stored, dict):
        return False
    if stored == expected:
        return True
    if expected.get('container') != 'mp4' or 'container' in stored:
        return False
    without_container=dict(expected)
    without_container.pop('container',None)
    return stored == without_container


def _ct_mp4_verify(path, owner, probe, *, return_info=False):
    info = _ct_ffprobe(path, probe, count=True)
    ok = False
    if info and _ct_mp4_owner_equivalent(_ct_mp4_owner_from_info(info), owner):
        streams = info.get('streams', [])
        video = [s for s in streams if s.get('codec_type') == 'video']
        audios = [s for s in streams if s.get('codec_type') == 'audio']
        if (len(video) == 1 and
                video[0].get('codec_name') == owner.get('codec', 'h264').split('+')[0] and
                int(video[0].get('width', -1)) == owner['mp4_width'] and
                int(video[0].get('height', -1)) == owner['mp4_height'] and
                int(video[0].get('nb_read_frames') or -1) == owner['frame_count']):
            rate_ok = False
            try:
                from fractions import Fraction as _ct_fraction
                actual_rate = video[0].get('avg_frame_rate', '0/0')
                if actual_rate in ('0/0', '0/1', None, '') or owner['frame_count'] == 1:
                    actual_rate = video[0].get('r_frame_rate', '0/0')
                if actual_rate in ('0/0', '0/1', None, '') and owner['frame_count'] == 1:
                    rate_ok = True
                else:
                    fps_val = float(_ct_fraction(actual_rate))
                    tol = max(.001, owner['fps'] * .001)
                    if owner.get('container') in ('mkv', 'webm'):
                        # Matroska/WebM uses 1 ms timestamp ticks.
                        dur = owner['frame_count'] / owner['fps']
                        tick_tol = abs(owner['frame_count'] / max(.001, dur - .0015) - owner['fps'])
                        tol = max(tol, tick_tol)
                    rate_ok = abs(fps_val - owner['fps']) <= tol
            except (ValueError, ZeroDivisionError, TypeError):
                rate_ok = False
            if rate_ok and (not owner.get('video_pixel_format') or video[0].get('pix_fmt') == owner['video_pixel_format']):
                if owner['audio_present']:
                    ok = (len(audios) == 1 and audios[0].get('codec_name') == owner.get(
                        'audio_codec', 'opus' if owner.get('container') == 'webm' else 'aac'))
                else:
                    ok = not audios
    if return_info:
        return ok, info
    return ok


def _ct_mp4_existing_frames(folder, rows, clip, dbname, utc, filename_prefix='DrawThings',
                            require_16bit=False, trusted_paths=None):
    """Return a trusted complete PNG sequence or None (then stream from DB)."""
    base = filename_prefix + '_' + _ct_dt_from_epoch_us(rows[0][0], utc).strftime('%Y%m%d_%H%M%S_%f')
    # Escape '%' in directory/base prefix so FFmpeg image2 treats only _%06d as a specifier.
    pattern = str(folder / (base + '_')).replace('%', '%%') + '%06d.png'
    for row in rows:
        unix_us, lineage, logical, _, _, h = row
        path = folder / (base + '_%06d.png' % (h['index_in_a_clip'] + 1))
        if not path.is_file() or path.is_symlink():
            return None
        if trusted_paths is not None and path in trusted_paths:
            continue
        owner = _ct_provenance_in_file(path)
        if not owner or any((owner.get(k) != v for k, v in {
                'database_name': dbname, 'clip_id': clip['id'],
                'frame_index': h['index_in_a_clip'], 'lineage': lineage,
                'logical_time': logical, 'seed': h['seed'],
                'wall_clock_raw': h['wall_clock']}.items())):
            return None
        if owner.get('content_type') != 'video_frame':
            return None
        if require_16bit and '16-bit' not in owner.get('image_encoding', ''):
            return None
        try:
            _ct_verify_idat_stream(path, clip['width'], clip['height'],
                                   16 if '16-bit' in owner.get('image_encoding', '') else 8)
        except Exception:
            return None
    return pattern


def _ct_mp4_temp_audio(conn, clip, desc, folder, dbname, *, no_birthtime=False,
                       source_audio_dir=None):
    """Make temporary or reuse existing WAV; never leave a new standalone WAV."""
    if desc is None:
        return None, None
    owner = {'source':'ComfyThings Draw Things clip audio','database_name':dbname,
             'clip_id':clip['id'], 'clip_audio_tensor_id':desc['id'],
             'source_fpzip_sha256':desc['encoded_sha256'],
             'sample_rate_hz':desc['rate'], 'sample_rate_inferred':True,
             'channels':desc['channels'], 'samples_per_channel':desc['samples'],
             'fps':clip['fps'],'frame_count':clip['count']}
    # Reuse verified WAVs in previously exported clip folders, even when
    # MP4-only mode puts its output in the root. Never create a standalone WAV.
    for directory in ([source_audio_dir] if source_audio_dir is not None else []) + [folder]:
        for filename in (directory.name+'.wav','audio.wav'):
            current = directory/filename
            if current.is_file() and not current.is_symlink() and _ct_wav_owner(current) == owner:
                return current, None
    fd, tmpname = _ct_tempfile.mkstemp(prefix='.comfythings-mp4-', suffix='.wav', dir=str(folder))
    tmp = _ct_Path(tmpname)
    try:
        samples = _ct_audio_samples(desc)
        with _ct_os.fdopen(fd, 'wb') as f:
            fd=-1
            for part in _ct_wav_chunks(desc, samples, owner):
                f.write(part)
        return tmp, tmp
    except BaseException:
        tmp.unlink(missing_ok=True)
        raise
    finally:
        if fd != -1:
            _ct_os.close(fd)


def _ct_cleanup_abandoned_mp4(root):
    """Clean failed staging in the root (MP4-only) and clip folders (both)."""
    removed=0
    if not root.is_dir():
        return 0
    folders=[root] + [p for p in root.iterdir() if p.is_dir() and not p.is_symlink()]
    videos = root/'videos'
    if videos.is_dir() and not videos.is_symlink():
        folders.extend(p for p in videos.iterdir() if p.is_dir() and not p.is_symlink())
    for folder in folders:
        for glob_pat in ('.comfythings-mp4-*', '.comfythings-workflow-*', '.comfythings-meta-*'):
            for path in folder.glob(glob_pat):
                if (path.suffix not in ('.mp4', '.mov', '.mkv', '.webm', '.wav', '.progress', '.ffmeta') or
                        path.is_symlink() or not path.is_file()):
                    continue
                try:
                    path.unlink()
                    removed += 1
                except OSError:
                    pass
    return removed


def _ct_choose_root_mp4_path(root, stem, dbname, clip_id, claimed, *,
                             video_format="mp4", encoding_profile=None, probe=None):
    """Stable, provenance-aware video name in the export directory."""
    existing = []
    if root.is_dir():
        for candidate in root.glob(stem + '*.' + video_format):
            tail = candidate.stem[len(stem):]
            if tail and not _CT_SUFFIX_INDEX_RE.fullmatch(tail):
                continue
            if candidate in claimed or candidate.is_symlink() or not candidate.is_file():
                continue
            owner = _ct_mp4_owner(candidate, probe)
            if (owner and owner.get('database_name') == dbname and owner.get('clip_id') == clip_id
                    and (encoding_profile is None or owner.get('encoding_profile') == encoding_profile)):
                existing.append((0 if not tail else int(tail[1:]), candidate))
    if existing:
        path = min(existing)[1]
        claimed.add(path)
        return path
    for n in range(1000000):
        candidate = root / (stem + ('' if n == 0 else '_' + str(n)) + '.' + video_format)
        if candidate in claimed or candidate.exists() or candidate.is_symlink():
            continue
        claimed.add(candidate)
        return candidate
    raise CTError('too many MP4 filename collisions for ' + stem)


def _ct_mp4_decode_ok(ffmpeg, path):
    """Decode the complete media streams instead of trusting header metadata."""
    try:
        check = _ct_subprocess.run(
            [ffmpeg, '-hide_banner', '-nostdin', '-v', 'error', '-xerror',
             '-i', str(_ct_Path(path).resolve()), '-f', 'null', '-'],
            stdout=_ct_subprocess.DEVNULL, stderr=_ct_subprocess.DEVNULL,
            timeout=3600, check=False)
        return check.returncode == 0
    except (OSError, _ct_subprocess.TimeoutExpired):
        return False


def _ct_mp4_rgb24(pixels, *, assume_finite=False):
    np = _ct_np()
    rgb = np.asarray(pixels, dtype=np.float32)
    if rgb.ndim != 3 or rgb.shape[-1] != 3 or (not assume_finite and not np.isfinite(rgb).all()):
        raise CTError('invalid RGB tensor for MP4')
    return np.rint((np.clip(rgb, -1.0, 1.0).astype(np.float64) * 0.5 + 0.5) * 255.0).astype('u1').tobytes()


def _ct_mp4_rgb48_rows(pixels, *, assume_finite=False):
    """Stream PNG-equivalent RGB16 little-endian bands without another lossy stage."""
    np = _ct_np()
    rgb = np.asarray(pixels, dtype=np.float32)
    if rgb.ndim != 3 or rgb.shape[-1] != 3 or (not assume_finite and not np.isfinite(rgb).all()):
        raise CTError('invalid RGB tensor for 16-bit video')
    height = rgb.shape[0]
    for y0 in range(0, height, 64):
        band = rgb[y0:min(y0 + 64, height)]
        yield np.rint((np.clip(band, -1.0, 1.0).astype(np.float64) * 0.5 + 0.5) * 65535.0).astype('<u2').tobytes()


def _ct_ffmpeg_encode_mp4(ffmpeg, temp, clip, rows, index, conn, png_pattern,
                           audio_path, owner, progress=None, video_format="mp4", video_quality="default",
                           workflow_metadata=None):
    """Encode from existing PNGs or pipe decoded DB RGB frames to stdin.

    Metadata is supplied via a private ffmetadata file to avoid OS ARG_MAX /
    Windows 32 KiB limits and process-listing exposure.
    """
    fps = format(clip['fps'], '.12g')
    width, height = clip['width'], clip['height']
    spec = _ct_video_profile(video_format, video_quality)
    meta_file = None
    cmd = [ffmpeg, '-hide_banner', '-nostdin', '-loglevel', 'error', '-y']
    if png_pattern:
        cmd += ['-framerate', fps, '-start_number', '1', '-i', png_pattern]
    else:
        cmd += ['-f', 'rawvideo', '-pixel_format', 'rgb48le' if spec['input_bits'] == 16 else 'rgb24',
                '-video_size', f'{width}x{height}', '-framerate', fps, '-i', 'pipe:0']
    next_input = 1
    audio_input = None
    if audio_path:
        cmd += ['-i', str(_ct_Path(audio_path).resolve())]
        audio_input = next_input
        next_input += 1
    meta_entries = {'comment': 'ComfyThingsMP4:' + json_text(owner)}
    if workflow_metadata is not None:
        meta_entries.update(_ct_workflow_metadata_dict(workflow_metadata))
    meta_file = _ct_write_ffmetadata_file(temp.parent, meta_entries)
    cmd += ['-f', 'ffmetadata', '-i', str(meta_file)]
    meta_input = next_input
    cmd += ['-map', '0:v:0']
    if audio_input is not None:
        cmd += ['-map', f'{audio_input}:a:0']
    cmd += ['-map_metadata', str(meta_input)]
    cmd += ['-frames:v', str(clip['count']), '-c:v', spec['encoder']]
    if video_quality == 'default' and video_format == 'webm':
        cmd += ['-deadline', 'good', '-cpu-used', '3', '-crf', '28', '-b:v', '0']
    elif video_quality == 'lossless':
        cmd += ['-level', '3', '-slicecrc', '1']
    else:
        cmd += ['-preset', 'medium', '-crf', spec['crf']]
    cmd += ['-pix_fmt', spec['pixel']]
    if spec['padded']:
        cmd += ['-vf', 'pad=ceil(iw/2)*2:ceil(ih/2)*2']
    if audio_input is not None:
        cmd += ['-c:a', spec['audio']]
        if video_quality != 'lossless':
            cmd += ['-b:a', '192k']
        # Scope duration trimming strictly to the audio filtergraph so -frames:v
        # solely controls video length (no float-rounding frame drop).
        dur_str = format(clip['count'] / clip['fps'], '.9f')
        cmd += ['-af', f'apad,atrim=0:{dur_str}']
    else:
        cmd += ['-an']
    if video_format in ('mp4', 'mov'):
        cmd += ['-movflags', '+faststart+use_metadata_tags']
    cmd += ['-f', 'matroska' if video_format == 'mkv' else video_format, str(temp)]
    fd, progress_name = _ct_tempfile.mkstemp(prefix='.comfythings-mp4-',
                                             suffix='.progress', dir=str(temp.parent))
    _ct_os.close(fd)
    cmd[1:1] = ['-progress', progress_name, '-stats_period', '0.5']

    def show_encoded_frames():
        if progress is None:
            return
        try:
            with open(progress_name, 'rb') as pf:
                pf.seek(0, 2)
                size = pf.tell()
                pf.seek(max(0, size - 4096))
                data = pf.read().decode('utf-8', errors='replace')
            matches = _CT_FFMPEG_FRAME_RE.findall(data)
            count = int(matches[-1]) if matches else 0
        except (OSError, ValueError):
            count = 0
        progress.done = max(progress.done, min(clip['count'], count))
        progress.show(getattr(progress, 'encoding_label', 'Encoding %s' % video_format.upper()))

    try:
        with _ct_tempfile.TemporaryFile() as err:
            proc = _ct_subprocess.Popen(
                cmd,
                stdin=_ct_subprocess.PIPE if not png_pattern else _ct_subprocess.DEVNULL,
                stdout=_ct_subprocess.DEVNULL,
                stderr=err)
            deadline = _ct_time.monotonic() + 3600
            broken_pipe = False
            try:
                if not png_pattern:
                    for frame_ordinal, row in enumerate(rows, 1):
                        if _ct_time.monotonic() > deadline:
                            raise CTError('FFmpeg encoding exceeded one-hour timeout')
                        _, lineage, logical, _, _, _ = row
                        tensor_id, w, hgt = index[(lineage, logical)]
                        if proc.poll() is not None:
                            broken_pipe = True
                            break
                        pixels = _ct_decode_pixels(conn, tensor_id, w, hgt)
                        try:
                            if spec['input_bits'] == 16:
                                for raw_band in _ct_mp4_rgb48_rows(pixels, assume_finite=True):
                                    proc.stdin.write(raw_band)
                            else:
                                proc.stdin.write(_ct_mp4_rgb24(pixels, assume_finite=True))
                        except (BrokenPipeError, OSError):
                            broken_pipe = True
                            break
                        if progress is not None and (frame_ordinal % 3 == 0 or frame_ordinal == clip['count']):
                            show_encoded_frames()
                    try:
                        proc.stdin.close()
                    except OSError:
                        broken_pipe = True
                while True:
                    try:
                        code = proc.wait(timeout=0.5)
                        break
                    except _ct_subprocess.TimeoutExpired:
                        show_encoded_frames()
                        if _ct_time.monotonic() > deadline:
                            raise CTError('FFmpeg encoding exceeded one-hour timeout')
                if code == 0 and not broken_pipe and progress is not None:
                    progress.done = clip['count']
                    progress.show(getattr(progress, 'encoding_label', 'Encoding %s' % video_format.upper()))
            except BaseException:
                if proc.stdin is not None and not proc.stdin.closed:
                    try:
                        proc.stdin.close()
                    except OSError:
                        pass
                if proc.poll() is None:
                    proc.kill()
                proc.wait()
                raise
            if code or broken_pipe:
                err.seek(0, 2)
                end = err.tell()
                err.seek(max(0, end - 12_000))
                detail = err.read().decode('utf-8', 'replace').strip()
                raise CTError('FFmpeg failed (%s): %s' % (code, detail[-2500:]))
    finally:
        if meta_file is not None:
            meta_file.unlink(missing_ok=True)
        _ct_Path(progress_name).unlink(missing_ok=True)


def _ct_export_mp4(conn, index, clip, rows, folder, dbname, utc, no_audio,
                   *, ffmpeg_tools=None, dry_run=False, no_birthtime=False, show_progress=True,
                   destination=None, frame_source_dir=None, video_format='mp4', video_quality='default',
                   filename_prefix='DrawThings', video_status=None, workflow_metadata=None,
                   verify=True, trusted_frames=None):
    """Export a full clip atomically, with deterministic ownership and resume."""
    if len(rows) != clip['count'] or [r[5]['index_in_a_clip'] for r in rows] != list(range(clip['count'])):
        raise CTError('clip %s is missing ordered frames; MP4 export requires a complete clip'
                      % clip['id'])
    if dry_run:
        return 'planned'
    if not ffmpeg_tools:
        ffmpeg_tools = _ct_ffmpeg_tools(video_format, video_quality)
    ffmpeg, probe = ffmpeg_tools
    desc = None
    if clip['audio_id'] and not no_audio:
        try:
            desc = _ct_audio_tensor_descriptor(conn, clip)
        except Exception as exc:
            print('    WARNING: clip %s audio cannot be decoded; making silent MP4: %s' %
                  (clip['id'], exc), file=_ct_sys.stderr)
    spec = _ct_video_profile(video_format, video_quality)
    owner = {'source': _CT_MP4_SOURCE, 'database_name': dbname,
             'clip_id': clip['id'], 'frame_count': clip['count'],
             'fps': clip['fps'], 'mp4_width': (clip['width'] + 1) // 2 * 2 if spec['padded'] else clip['width'],
             'mp4_height': (clip['height'] + 1) // 2 * 2 if spec['padded'] else clip['height'],
             'audio_present': bool(desc), 'codec': spec['codec'] + '+' + spec['audio_codec'] if desc else spec['codec'],
             'container': video_format,
             'input_fingerprint': _ct_mp4_plan_fingerprint(clip, rows, index, desc),
             'encoding_profile': spec['profile']}
    if video_quality != 'default':
        owner['video_pixel_format'] = spec['pixel']
        owner['audio_codec'] = spec['audio_codec']
    if destination is None:
        raise CTError('internal error: video destination must be explicit')
    dest = destination
    work_dir = dest.parent
    existing_frames_dir = frame_source_dir if frame_source_dir is not None else folder
    if dest.exists() or dest.is_symlink():
        if dest.is_symlink() or not dest.is_file():
            raise CTError('MP4 destination is not a regular file: ' + str(dest))
        ok, info = _ct_mp4_verify(dest, owner, probe, return_info=True)
        previous = _ct_mp4_owner_from_info(info)
        if previous is None or previous.get('database_name') != dbname or previous.get('clip_id') != clip['id']:
            raise CTError('unrelated or unverifiable video file occupies ' + str(dest))
        if ok and _ct_mp4_owner_equivalent(previous, owner) and (not verify or _ct_mp4_decode_ok(ffmpeg, dest)):
            return 'verified'
        repair = True
    else:
        repair = False
    if video_format == 'mp4' and not repair and not dest.exists():
        base = filename_prefix + '_' + _ct_dt_from_epoch_us(rows[0][0], utc).strftime('%Y%m%d_%H%M%S_%f')
        output_root = dest.parent.parent
        candidates = [existing_frames_dir / _CT_MP4_NAME, output_root / (base + '.mp4')]
        candidates.extend(sorted(output_root.glob(base + '_*.mp4')))
        candidates.extend(sorted(output_root.glob(base + '*/video.mp4')))
        for legacy in dict.fromkeys(candidates):
            if legacy == dest or legacy.is_symlink() or not legacy.is_file():
                continue
            ok, legacy_info = _ct_mp4_verify(legacy, owner, probe, return_info=True)
            old_owner = _ct_mp4_owner_from_info(legacy_info)
            if (ok and _ct_mp4_owner_equivalent(old_owner, owner)
                    and (not verify or _ct_mp4_decode_ok(ffmpeg, legacy))):
                dest.parent.mkdir(parents=True, exist_ok=True)
                _ct_link_or_copy_exclusive(legacy, dest)
                legacy.unlink()
                if legacy.parent != output_root:
                    try:
                        legacy.parent.rmdir()
                    except OSError:
                        pass
                return 'verified'
    work_dir.mkdir(parents=True, exist_ok=True)
    pattern = (_ct_mp4_existing_frames(existing_frames_dir, rows, clip, dbname, utc, filename_prefix,
                                       require_16bit=(spec['input_bits'] == 16),
                                       trusted_paths=trusted_frames)
               if existing_frames_dir.is_dir() else None)
    audio_path = None
    temp_audio = None
    temp = None
    try:
        audio_path, temp_audio = _ct_mp4_temp_audio(conn, clip, desc, work_dir, dbname,
                                                    source_audio_dir=existing_frames_dir)
        fd, name = _ct_tempfile.mkstemp(prefix='.comfythings-mp4-', suffix='.' + video_format, dir=str(work_dir))
        _ct_os.close(fd)
        temp = _ct_Path(name)
        if video_status is not None:
            video_status.encoding(clip['count'], video_format)
            prog = video_status
        else:
            prog = _CTProgress(clip['count'], enabled=show_progress, show_detail=True, animate=True)
            prog.show(f'Clip {clip["id"]} | Encoding {video_format.upper()}')
        try:
            _ct_ffmpeg_encode_mp4(ffmpeg, temp, clip, rows, index, conn, pattern, audio_path, owner,
                                  progress=prog, video_format=video_format, video_quality=video_quality,
                                  workflow_metadata=workflow_metadata)
        finally:
            if video_status is not None:
                prog.clear()
            else:
                prog.cancel()
        if video_status is not None:
            video_status.stage(f'Verifying {video_format.upper()}')
        ok, new_info = _ct_mp4_verify(temp, owner, probe, return_info=True)
        if not ok:
            raise CTError('new video failed metadata, dimensions, codec, audio or frame-count verification')
        if workflow_metadata is not None and not _ct_video_metadata_complete(new_info, workflow_metadata):
            raise CTError('new video failed embedded workflow/source metadata verification')
        if verify and not _ct_mp4_decode_ok(ffmpeg, temp):
            raise CTError('new video fails full video/audio decode verification')
        try:
            _ct_set_created_time(temp, rows[0][0], set_birthtime=(
                _ct_sys.platform == 'darwin' and not no_birthtime))
        except OSError as exc:
            print('    WARNING: video timestamp update failed: ' + str(exc), file=_ct_sys.stderr)
        if repair:
            current = _ct_mp4_owner(dest, probe)
            if not current or current.get('database_name') != dbname or current.get('clip_id') != clip['id']:
                raise CTError('previous video ownership changed; refusing replacement')
        if video_status is not None:
            video_status.stage(f'Saving {video_format.upper()}')
        _ct_publish_temp(temp, dest, repair=repair)
        return 'saved'
    finally:
        if temp_audio is not None:
            temp_audio.unlink(missing_ok=True)
        if temp is not None:
            temp.unlink(missing_ok=True)

_CT_WORKER_CONN = None


def _ct_worker_init(db_path):
    global _CT_WORKER_CONN
    _CT_WORKER_CONN = _ct_read_only_connection(db_path, check_integrity=False)


def _ct_worker_render_png(job):
    """Top-level picklable worker: decode FPZIP, write PNG, validate temp file."""
    (temp_path, tensor_id, width, height, meta, workflow, api, blob,
     provenance, bit_depth, png_filter, compression_level, clip_info,
     deep_verify, unix_us, set_birthtime) = job
    temp = _ct_Path(temp_path)
    try:
        pixels = _ct_decode_pixels(_CT_WORKER_CONN, tensor_id, width, height)
        _ct_write_rgb_png(temp, pixels, meta, workflow, api, blob, provenance,
                          bit_depth, png_filter, compression_level,
                          output_fd=None, clip_info=clip_info,
                          sync_file=False, assume_finite=True)
        _ct_validate_export(temp, provenance, (width, height), bit_depth,
                            meta, workflow, api, deep_pixels=deep_verify,
                            clip_info=clip_info, history_blob=blob)
        timestamp_warning = None
        try:
            _ct_set_created_time(temp, unix_us, set_birthtime=set_birthtime)
        except OSError as exc:
            timestamp_warning = str(exc)
        return {'ok': True, 'timestamp_warning': timestamp_warning}
    except Exception as exc:
        try:
            temp.unlink(missing_ok=True)
        except OSError:
            pass
        return {'ok': False, 'error': str(exc)}


def _ct_parse_args(argv=None):
    p = _ct_argparse.ArgumentParser(
        description='ComfyThings %s: Draw Things database -> ComfyUI PNGs, workflows and video (atomic/resumable)' % CT_VERSION)
    p.add_argument('database', type=_ct_Path,
                   help='Draw Things database COPY (extension .sqlite3 optional)')
    p.add_argument('output_dir', type=_ct_Path, nargs='?', default=None,
                   help='destination directory (default: database name, in current directory)')
    recovery_options = p.add_mutually_exclusive_group()
    recovery_options.add_argument('--recover-empty-slots', dest='recover_empty_slots',
                                  action='store_true', default=True,
                                  help='enable strictly validated empty-ID still-image recovery (default: enabled)')
    recovery_options.add_argument('--no-recover-empty-slots', dest='recover_empty_slots',
                                  action='store_false',
                                  help='disable empty-ID recovery and use standard strict tensor selection')
    p.add_argument('--recovery-only', action='store_true',
                   help='process only strict recovered still histories (no video; unchanged files verified/reused)')
    p.add_argument('--recover-editing-sequences', action='store_true', default=False,
                   help='opt in to strictly guarded editing-sequence still-image recovery (off by default)')
    p.add_argument('--editing-recovery-only', action='store_true',
                   help='export only strict editing-sequence recoveries; automatically enables --recover-editing-sequences')
    p.add_argument('--bit-depth', choices=(8, 16), type=int, default=8,
                   help='RGB PNG precision: 8 (default, smaller files) or 16 (maximum fidelity)')
    p.add_argument('--png-filter', choices=('adaptive', 'none'), default='adaptive',
                   help='lossless scanline filtering: adaptive (default) or none')
    p.add_argument('--compression-level', type=int, default=9,
                   help='zlib compression level 0..9 (default 9)')
    p.add_argument('--dry-run', action='store_true',
                   help='inspect planned exports without writing image files')
    p.add_argument('--no-set-birthtime', action='store_true',
                   help='do not attempt to set macOS Date Created from history')
    p.add_argument('--utc', action='store_true',
                   help='use UTC for filename timestamps (default: local time)')
    p.add_argument('--no-progress', action='store_true',
                   help='disable animated progress, showing concise phases and final summary')
    p.add_argument('--no-integrity-check', action='store_true',
                   help='skip full SQLite PRAGMA quick_check for trusted database copies (default: check)')
    p.add_argument('--offline', action='store_true',
                   help='disable online Civitai model-family lookups (also skipped during --dry-run)')
    p.add_argument('--jobs', type=int, default=1, metavar='N',
                   help='parallel PNG export workers (default: 1; 0 = auto up to 8 cores)')
    p.add_argument('--verbose', '-v', action='store_true',
                   help='show per-clip and per-image details; disables live progress bars')
    verification = p.add_mutually_exclusive_group()
    verification.add_argument('--verify', dest='verify', action='store_true',
                              help='deep-check the zlib pixel stream (default; retained for compatibility)')
    verification.add_argument('--no-verify', dest='verify', action='store_false',
                              help='skip deep pixel-stream/video-decode checks for newly exported files')
    p.set_defaults(verify=True)
    video = p.add_argument_group('Video', 'Videos embed ComfyUI workflows by default; separate workflow PNGs are opt-in.')
    video.add_argument('--images-only', action='store_true',
                       help='export ordinary still-image PNGs only; suppress ALL video-related exports')
    video.add_argument('--videos-only', '--no-images', dest='videos_only', action='store_true',
                       help='suppress ordinary still images only; other video outputs retain their defaults and opt-ins')
    video.add_argument('--no-videos', action='store_true',
                       help='suppress encoded video files; --video-workflows explicitly requests optional PNGs')
    video.add_argument('--video-workflows', action='store_true',
                       help='additionally export a separate first-frame ComfyUI video workflow PNG')
    video.add_argument('--video-workflows-only', action='store_true',
                       help='export only video workflow PNGs: no ordinary images, videos, WAVs or other frames')
    video.add_argument('--video-export-frames', action='store_true',
                       help='also export every video frame as PNG; the first numbered frame includes its video workflow')
    video.add_argument('--video-export-audio', action='store_true',
                       help='also export a clip-named standalone WAV (does not affect encoded-video audio)')
    video.add_argument('--video-format', choices=('mp4', 'mov', 'mkv', 'webm'), default=None,
                       help='video container (default: mp4; mkv for lossless); WebM defaults to VP9/Opus')
    video.add_argument('--video-quality', choices=_CT_VIDEO_QUALITIES, default='default',
                       help='default=H.264 CRF18; high=H.264 CRF14; professional=10-bit HEVC; lossless=16-bit FFV1/float PCM MKV')
    p.add_argument('--filename-prefix', default='DrawThings', metavar='PREFIX',
                   help='filename and clip-folder stem prefix (default: DrawThings), e.g. ExamplePrefix')
    p.add_argument('--limit', type=int, default=0,
                   help='only export first N generated images (0 = all)')
    video.add_argument('--embed-existing-video-workflows', action='store_true',
                       help='embed workflow and source metadata from matching PNGs into videos without a database')
    video.add_argument('--recursive', action='store_true',
                       help='in existing-video directory mode, scan subdirectories for video files')
    p.add_argument('--version', action='version', version='ComfyThings ' + CT_VERSION)
    a = p.parse_args(argv)
    if a.embed_existing_video_workflows:
        if a.output_dir is not None:
            p.error('existing-video mode accepts one video file or directory (no output directory)')
        return a, p
    if a.recursive:
        p.error('--recursive requires --embed-existing-video-workflows')
    if a.jobs < 0:
        p.error('--jobs must be >= 0')
    a.jobs = min(_ct_os.cpu_count() or 1, 8) if a.jobs == 0 else a.jobs
    try:
        a.filename_prefix = _ct_filename_prefix(a.filename_prefix)
    except ValueError as exc:
        p.error('--filename-prefix: ' + str(exc))
    if a.video_format is None:
        a.video_format = 'mkv' if a.video_quality == 'lossless' else 'mp4'
    try:
        _ct_video_profile(a.video_format, a.video_quality)
    except CTError as exc:
        p.error(str(exc))
    if not a.database.exists() and a.database.suffix.casefold() != '.sqlite3':
        a.database = _ct_Path(str(a.database) + '.sqlite3')
    if a.output_dir is None:
        a.output_dir = _ct_Path(a.database.stem)
    if a.limit < 0:
        p.error('--limit must be >= 0')
    if a.editing_recovery_only:
        if a.recovery_only:
            p.error('--editing-recovery-only conflicts with --recovery-only')
        if (a.videos_only or a.video_workflows_only or a.video_export_frames or
                a.video_export_audio or a.video_workflows is True):
            p.error('--editing-recovery-only conflicts with video export options')
        a.recover_editing_sequences = True
        a.images_only = True
    if a.recovery_only:
        if not a.recover_empty_slots:
            p.error('--recovery-only cannot be combined with --no-recover-empty-slots')
        if (a.videos_only or a.video_workflows_only or a.video_export_frames or
                a.video_export_audio or a.video_workflows is True):
            p.error('--recovery-only conflicts with video export options')
        a.images_only = True
    if a.images_only and (a.videos_only or a.video_workflows_only or a.video_export_frames
                          or a.video_export_audio or a.video_workflows is True):
        p.error('--images-only conflicts with explicit video export options')
    if a.video_workflows_only and (a.video_export_frames or a.video_export_audio or a.images_only):
        p.error('--video-workflows-only cannot be combined with frames, WAVs or --images-only')
    a.export_mp4 = not (a.no_videos or a.images_only or a.video_workflows_only)
    a.export_frames = a.video_export_frames and not a.images_only and not a.video_workflows_only
    a.export_audio = a.video_export_audio and not a.images_only and not a.video_workflows_only
    a.export_workflows = (not a.images_only and (a.video_workflows_only or a.video_workflows))
    if a.videos_only and not (a.export_mp4 or a.export_frames or a.export_audio or a.export_workflows):
        p.error('--videos-only with --no-videos requires at least one video sub-output (--video-workflows, --video-export-frames, or --video-export-audio)')
    if a.limit and a.export_mp4:
        p.error('--limit cannot be combined with encoded video export; clips must be complete (use --no-videos)')
    if not 0 <= a.compression_level <= 9:
        p.error('--compression-level must be between 0 and 9')
    if a.database.resolve() == a.output_dir.resolve():
        p.error('output directory cannot be the database file')
    if a.output_dir.is_symlink() or (a.output_dir.exists() and not a.output_dir.is_dir()):
        p.error('output path exists but is not a directory (or is a symlink)')
    return a, p


def _ct_prepare_database(a, prep):
    if a.no_integrity_check:
        prep.begin('Opening database (integrity check skipped by request)')
        conn = _ct_read_only_connection(a.database, check_integrity=False)
    else:
        prep.begin('Checking SQLite database integrity')
        conn = _ct_read_only_connection(a.database)
    prep.finish()
    try:
        prep.begin('Counting database records')
        def _prepare_count(table):
            try:
                return conn.execute('SELECT COUNT(*) FROM ' + table).fetchone()[0]
            except _ct_sqlite3.OperationalError as error:
                if 'no such table' in str(error):
                    return None
                raise
        tensor_count = _prepare_count('tensordata')
        history_count = _prepare_count('tensorhistorynode')
        prep.finish()
        prep.begin('Indexing image tensors', total=tensor_count)
        index = _ct_tensor_index(conn, progress=prep)
        prep.finish()
        prep.begin('Scanning generation histories', total=history_count)
        all_records, damaged_history = _ct_collect_history(conn, progress=prep)
        prep.finish()
        video_requested = (a.export_mp4 or a.export_frames or a.export_audio or a.export_workflows)
        clips = {}
        if video_requested:
            prep.begin('Reading video clip records')
            clips = _ct_read_clips(conn)
            prep.finish()
        prep.begin('Validating clip histories')
        clip_groups, video_warnings = (_ct_preflight_video(all_records, clips)
                                       if video_requested else ({}, []))
        prep.finish()
        resolved_tensor_clips = {}
        if video_requested and clip_groups:
            prep.begin('Resolving video frame tensors', total=sum(len(rows) for rows in clip_groups.values()))
            resolved_tensor_clips = _ct_resolve_video_tensor_streams(
                conn, index, clip_groups, clips, progress=prep)
            prep.finish()
        resolved_still_images = {}
        placeholder_resolved = set()
        shared_placeholder_resolved = set()
        editing_append_resolved = set()
        if not (a.videos_only or a.video_workflows_only):
            still_ambiguous_count = sum(
                r[5]['clip_id'] == -1 and
                isinstance(index.get((r[1], r[2])), CTError) and
                str(index[(r[1], r[2])]).startswith('ambiguous image tensor references')
                for r in all_records)
            if still_ambiguous_count:
                prep.begin('Resolving still-image tensor references', total=still_ambiguous_count)
                resolved_still_images = _ct_resolve_still_tensor_references(
                    conn, index, all_records, progress=prep,
                    allow_empty_slot=a.recover_empty_slots,
                    placeholder_resolved=placeholder_resolved,
                    shared_placeholder_resolved=shared_placeholder_resolved,
                    allow_editing_append=a.recover_editing_sequences,
                    editing_append_resolved=editing_append_resolved)
                prep.finish()
        return {
            'conn': conn, 'index': index, 'all_records': all_records,
            'damaged_history': damaged_history, 'clips': clips,
            'clip_groups': clip_groups, 'video_warnings': video_warnings,
            'resolved_tensor_clips': resolved_tensor_clips,
            'resolved_still_images': resolved_still_images,
            'placeholder_resolved': placeholder_resolved,
            'shared_placeholder_resolved': shared_placeholder_resolved,
            'editing_append_resolved': editing_append_resolved,
        }
    except BaseException:
        conn.close()
        raise


def _ct_prepare_video_layout(a, selected_clips, clip_groups, clips, progress, ffmpeg_tools):
    videos_root = a.output_dir / 'videos'
    video_dirs = {}
    split_dirs = {}
    mp4_destinations = {}
    claimed_dirs = set()
    claimed_legacy_dirs = set()
    claimed_mp4s = set()
    probe = ffmpeg_tools[1] if ffmpeg_tools else None
    for cid in sorted(selected_clips, key=lambda c: (clip_groups[c][0][0], c)):
        first = clip_groups[cid][0]
        dirname = a.filename_prefix + '_' + _ct_dt_from_epoch_us(first[0], a.utc).strftime('%Y%m%d_%H%M%S_%f')
        current, splits = _ct_choose_video_directory(
            videos_root, clips[cid], dirname, a.database.name, claimed_dirs)
        previous, old_splits = _ct_choose_video_directory(
            a.output_dir, clips[cid], dirname, a.database.name, claimed_legacy_dirs)
        prev_owned = (previous.is_dir() and
                      _ct_video_directory_owner(previous, a.database.name, cid) is not None)
        current_owned = (current.is_dir() and
                         _ct_video_directory_owner(current, a.database.name, cid) is not None)
        if (a.filename_prefix == 'DrawThings' and prev_owned and
                not current_owned and not current.exists() and not current.is_symlink() and not a.dry_run):
            videos_root.mkdir(parents=True, exist_ok=True)
            previous.rename(current)
            current_owned = True
            prev_owned = False
        if a.export_frames or a.export_audio or a.export_workflows:
            video_dirs[cid] = current
            split_dirs[cid] = list(splits) + ([previous] + old_splits if prev_owned else [])
        else:
            video_dirs[cid] = current if current_owned else previous if prev_owned else current
            split_dirs[cid] = []
        if a.export_mp4:
            mp4_destinations[cid] = _ct_choose_root_mp4_path(
                videos_root, dirname, a.database.name, cid, claimed_mp4s,
                video_format=a.video_format,
                encoding_profile=_ct_video_profile(a.video_format, a.video_quality)['profile'],
                probe=probe)
    for cid in sorted(selected_clips):
        if split_dirs[cid]:
            progress.message('    Reconciling prior split folders for clip %s...' % cid)
            moved, dup_frames, dup_audio = _ct_reunite_video_frames(
                video_dirs[cid], split_dirs[cid], a.database.name, cid, dry_run=a.dry_run)
            progress.message('    %s %d existing frame(s) into the canonical clip folder; '
                             '%s %d redundant PNG(s), %d redundant WAV(s)' % (
                                 'Would move' if a.dry_run else 'Moved', moved,
                                 'would remove' if a.dry_run else 'removed', dup_frames, dup_audio))
    for cid in sorted(selected_clips):
        folder = video_dirs[cid]
        if folder.is_dir() and not folder.is_symlink():
            status = _ct_normalize_legacy_video_audio(folder, a.database.name, cid, dry_run=a.dry_run)
            if status != 'unchanged':
                progress.message('    Clip %s: %s legacy audio.wav -> %s.wav' % (
                    cid, status.replace('-', ' '), folder.name))
    if a.export_workflows:
        for cid in sorted(selected_clips):
            if a.filename_prefix != 'DrawThings':
                continue
            status = _ct_migrate_old_workflow_first_frame(
                videos_root, video_dirs[cid], a.database.name, cid,
                clip_groups[cid][0], dry_run=a.dry_run,
                expected_dims=(clips[cid]['width'], clips[cid]['height']))
            if status != 'none':
                progress.message('    Clip %s: %s legacy first-frame PNG as workflow PNG' % (cid, status))
    return video_dirs, mp4_destinations


def _ct_is_connected_video_graph(workflow):
    node_types = {n.get('type') for n in workflow.get('nodes', [])}
    return {'SaveVideo', 'CreateVideo'} <= node_types and bool(workflow.get('links'))


def _ct_print_summary(a, stats, video_warnings, damaged_history, diagnostics):
    print()
    verb = 'planned' if a.dry_run else 'exported'
    if stats['images_exported']:
        print(f'Images {verb}: {stats["images_exported"]}')
    if stats['workflows_exported']:
        print(f'Video workflow PNGs {verb}: {stats["workflows_exported"]}')
    video_workflows_by_clip = stats['video_workflows_by_clip']
    if video_workflows_by_clip:
        connected = sum(v == 'connected' for v in video_workflows_by_clip.values())
        informational = sum(v == 'informational' for v in video_workflows_by_clip.values())
        print(f'Video workflows represented: {len(video_workflows_by_clip)} clip(s)')
        print(f'    Connected generation graphs: {connected}')
        print(f'    Informational-only workflows: {informational}')
    if stats['frames_exported']:
        print(f'Video frames {verb}: {stats["frames_exported"]} ({len(stats["videos_exported"])} clip(s))')
    audio_stats = stats['audio_stats']
    audio_exported = audio_stats['planned'] if a.dry_run else (audio_stats['saved'] + audio_stats['repaired'])
    if audio_exported:
        print(f'Audio files {verb}: {audio_exported}')
    mp4_stats = stats['mp4_stats']
    if mp4_stats['saved'] or mp4_stats['planned']:
        print(f'Video files {verb}: {mp4_stats["planned"] if a.dry_run else mp4_stats["saved"]}')
    if mp4_stats['verified']:
        print(f'Previously exported {a.video_format.upper()} files reused: {mp4_stats["verified"]}')
    already = stats['skipped'] + audio_stats['verified']
    if already:
        print(f'Previously exported files skipped: {already}')
    if stats['refreshed']:
        print(f'Outdated workflow PNGs updated: {stats["refreshed"]}')
    fixed = stats['repaired'] + audio_stats['repaired']
    if fixed:
        print(f'Previous exports repaired after validation failure: {fixed}')
    total_failed = stats['failed'] + audio_stats['failed'] + mp4_stats['failed']
    if total_failed:
        print(f'Errors: {total_failed}')
    _ct_diagnostic_report(video_warnings if not a.images_only else [],
                          damaged_history, diagnostics, verbose=a.verbose)
    if a.verbose:
        print(f'    Video details ({a.video_format.upper()}): {mp4_stats}')
        print(f'    PNG histories processed: {stats["records_total"]}')
        print(f'    PNGs {verb}: {stats["exported"]} (workflow updates: {stats["refreshed"]}; validation repairs: {stats["repaired"]})')
        print(f'    PNGs verified/reused: {stats["skipped"]}')
        print('    Audio details: ' + ', '.join(f'{name}={audio_stats[name]}'
              for name in ('saved', 'repaired', 'verified', 'planned', 'no-audio', 'failed')))
        if stats['noticed']:
            print(f'    Workflow notes embedded in {stats["noticed"]} PNG(s)')
    print()
    if a.dry_run:
        print(f'Would export to: {a.output_dir.resolve()}')
    else:
        print(f'Exported to: {a.output_dir.resolve()}')
    return total_failed


def ct_main(argv=None):
    a, _parser = _ct_parse_args(argv)
    if a.embed_existing_video_workflows:
        try:
            return _ct_reintegrate_existing_video_workflows(
                a.database, recursive=a.recursive, dry_run=a.dry_run,
                verbose=a.verbose, no_birthtime=a.no_set_birthtime)
        except KeyboardInterrupt:
            print('\nInterrupted; previously completed video updates remain intact.', file=_ct_sys.stderr)
            return 130
        except Exception as exc:
            print('ComfyThings ERROR: ' + str(exc), file=_ct_sys.stderr)
            return 1
    print('\n' + _ct_console_header(CT_VERSION), flush=True)
    prep = None
    progress = None
    video_status = None
    try:
        ffmpeg_tools_early = (_ct_ffmpeg_tools(a.video_format, a.video_quality)
                              if a.export_mp4 and not a.dry_run else None)
        print('\nPreparing: ' + a.database.name, flush=True)
        prep = _CTPreparation(enabled=not (a.no_progress or a.verbose))
        db_state = _ct_prepare_database(a, prep)
        conn = db_state['conn']
        index = db_state['index']
        all_records = db_state['all_records']
        damaged_history = db_state['damaged_history']
        clips = db_state['clips']
        clip_groups = db_state['clip_groups']
        video_warnings = db_state['video_warnings']
        resolved_tensor_clips = db_state['resolved_tensor_clips']
        resolved_still_images = db_state['resolved_still_images']
        placeholder_resolved = db_state['placeholder_resolved']
        shared_placeholder_resolved = db_state['shared_placeholder_resolved']
        editing_append_resolved = db_state['editing_append_resolved']
        try:
            selected_clips = set(clip_groups)
            records = [] if (a.videos_only or a.video_workflows_only) else [
                (r, 'image') for r in all_records if r[5]['clip_id'] == -1]
            if a.export_frames:
                records.extend((r, 'frame') for r in all_records if r[5]['clip_id'] != -1)
            if a.export_workflows:
                records.extend((rows[0], 'workflow') for rows in clip_groups.values()
                               if rows and rows[0][5]['index_in_a_clip'] == 0)
            records.sort(key=lambda rr: (rr[0][0], rr[0][1], rr[0][2],
                                         {'workflow': 0, 'frame': 1, 'image': 2}[rr[1]]))
            if a.recovery_only:
                records = [(r, kind) for r, kind in records if
                           kind == 'image' and (r[1], r[2]) in placeholder_resolved]
            if a.editing_recovery_only:
                records = [(r, kind) for r, kind in records if
                           kind == 'image' and (r[1], r[2]) in editing_append_resolved]
            if a.limit:
                records = records[:a.limit]
                selected_clips = {r[5]['clip_id'] for r, _ in records if r[5]['clip_id'] != -1}
            action = 'Planning' if a.dry_run else 'Exporting'
            print(f'{action}: {a.database.name}')
            filtering = 'Adaptive filtering' if a.png_filter == 'adaptive' else 'No filtering'
            if not a.videos_only:
                print(f'PNG: {a.bit_depth}-bit RGB, {filtering}, zlib level {a.compression_level}')
            if a.export_mp4:
                print('Video: %s (%s) with embedded audio when available (FFmpeg)' % (
                    a.video_format.upper(), 'VP9/Opus' if a.video_format == 'webm' else 'FFV1/PCM float32 16-bit RGB' if a.video_quality == 'lossless' else 'HEVC 10-bit/AAC' if a.video_quality == 'professional' else 'H.264 CRF14/AAC' if a.video_quality == 'high' else 'H.264/AAC'))
            print()
            if placeholder_resolved:
                print('    Empty-slot still recoveries identified: %d (validated narrow rule)' %
                      len(placeholder_resolved))
                if shared_placeholder_resolved:
                    print('    Including later non-generated tensor reuse: %d image(s)' %
                          len(shared_placeholder_resolved))
                print('    Other ambiguous histories remain conservatively unresolved.')
            if a.recover_editing_sequences:
                print('    Editing-sequence recoveries (opt-in): %d image(s)' %
                      len(editing_append_resolved))
                if a.verbose and editing_append_resolved:
                    print('    Editing-sequence history keys: ' + ', '.join(
                        '%s:%s' % key for key in sorted(editing_append_resolved)))
            if resolved_still_images:
                print('    Still-image tensor references resolved: %d image(s) in %d lineage(s)' % (
                    len(resolved_still_images), len({lin for lin, _ in resolved_still_images})))
                if a.verbose:
                    print('    Resolved still-image histories: ' + ', '.join(
                        '%s:%s' % pair for pair in sorted(resolved_still_images)))
                print()
            if resolved_tensor_clips:
                print('    Video tensor references resolved: %d frame(s) in %d clip(s)' % (
                    sum(resolved_tensor_clips.values()), len(resolved_tensor_clips)))
                if a.verbose:
                    print('    Resolved clip IDs: ' + ', '.join(map(str, sorted(resolved_tensor_clips))))
                print()
            if a.verbose:
                print(f'    Generation histories selected: {len(records)}')
                print('    Filename normalization: off')
                print('    Workflow policy: architecture-aware connected best-effort reconstruction')
                print(f'    Database: {a.database}')
                print(f'    Output directory: {a.output_dir}')
                if a.offline or a.dry_run:
                    print('    Civitai online lookups: disabled')
                if a.jobs > 1:
                    print(f'    Parallel PNG workers: {a.jobs}')
            if not a.dry_run:
                a.output_dir.mkdir(parents=True, exist_ok=True)
            from contextlib import nullcontext
            run_lock = nullcontext() if a.dry_run else _ct_output_lock(a.output_dir)
            with run_lock:
                if not a.dry_run:
                    old_staging = _ct_cleanup_abandoned_staging(a.output_dir)
                    old_staging += _ct_cleanup_abandoned_mp4(a.output_dir)
                    if old_staging:
                        print('    Recovered from previous interruption: removed %d abandoned staging file(s)'
                              % old_staging)
                exported = skipped = repaired = refreshed = 0
                failed = len(damaged_history)
                images_exported = frames_exported = workflows_exported = noticed = 0
                video_workflows_by_clip = {}
                videos_exported = set()
                lines = a.verbose or a.no_progress
                progress = _CTProgress(len(records), enabled=bool(records) and not (a.no_progress or a.verbose),
                                       planned=a.dry_run, animate=not a.dry_run)
                progress.errors = len(damaged_history)
                claimed = set()
                foreign_cache = {}
                text_cache = {}
                trusted_frames = set()
                cached_video_workflows = {}
                sync_dirs = set()
                resolver = _CTModelResolver(offline=(a.offline or a.dry_run))
                if not resolver.offline and records:
                    distinct_models = [r[5].get('model') or '' for r, _ in records]
                    resolver.pre_resolve(distinct_models)
                video_dirs, mp4_destinations = _ct_prepare_video_layout(
                    a, selected_clips, clip_groups, clips, progress, ffmpeg_tools_early)
                diagnostics = []
                if a.verbose:
                    for warning in video_warnings:
                        progress.message('    WARNING: ' + warning)
                    for lin, logical, reason in damaged_history:
                        progress.message(f'    ERROR: invalid history record lineage={lin} '
                                         f'logical_time={logical}: {reason}', error=True)
                pending_parallel = []
                use_parallel = (a.jobs > 1 and not a.dry_run and len(records) > 1)
                pool = (_CT_ProcessPoolExecutor(max_workers=a.jobs,
                                                 initializer=_ct_worker_init,
                                                 initargs=(str(a.database.resolve()),))
                        if use_parallel else None)
                try:
                    for i, (row, output_kind) in enumerate(records, 1):
                        unix_us, lineage, logical, ts_kind, blob, _light_h = row
                        try:
                            # Lazily decode the full 115-field dict only for exported records.
                            h = CTFlatTable(blob).dump()
                            stamp = _ct_dt_from_epoch_us(unix_us, a.utc)
                            stem = a.filename_prefix + '_' + stamp.strftime('%Y%m%d_%H%M%S_%f')
                            record_key = {
                                'database_name': a.database.name,
                                'lineage': lineage,
                                'logical_time': logical,
                                'wall_clock_raw': h['wall_clock'],
                                'seed': h['seed'],
                            }
                            tensor = index.get((lineage, logical))
                            if tensor is None:
                                raise CTError('generated-image record has no linked tensor')
                            if isinstance(tensor, Exception):
                                raise tensor
                            tensor_id, width, height = tensor
                            prompt, recovered = _ct_missing_prompt_recovery(conn, h, cache=text_cache)
                            meta = _ct_history_metadata(h, prompt, h['negative_text_prompt'] or '',
                                                        recovered_prompt=recovered)
                            cid = h['clip_id']
                            clip = clips[cid] if cid != -1 else None
                            if clip is not None:
                                if (width, height) != (clip['width'], clip['height']):
                                    raise CTError('video frame dimensions do not match parent clip')
                                resolution = resolver.resolve(str(meta.get('model') or ''))
                                workflow, api, notes = _ct_video_workflow(
                                    meta, clip, h['index_in_a_clip'], resolution=resolution,
                                    reconstruct=(output_kind == 'workflow' or h['index_in_a_clip'] == 0))
                            else:
                                resolution = resolver.resolve(str(meta.get('model') or ''))
                                workflow, api, notes, architecture_status, architecture_family = _ct_architecture_graph(
                                    meta, (width, height), resolution)
                            video_workflow_kind = None
                            if (clip is not None and h['index_in_a_clip'] == 0
                                    and output_kind in ('workflow', 'frame')):
                                video_workflow_kind = ('connected' if _ct_is_connected_video_graph(workflow)
                                                       else 'informational')
                            _ct_add_family_to_note(workflow, meta, resolution)
                            workflow, api = _ct_polish_workflow(
                                workflow, api, architecture_aware=(clip is None))
                            workflow, api = _ct_apply_filename_prefix(workflow, api, a.filename_prefix)
                            if (clip is not None and h['index_in_a_clip'] == 0
                                    and cid not in cached_video_workflows):
                                try:
                                    wf_payload = _ct_video_metadata_payload(workflow, api)
                                    wf_payload.update(_ct_video_source_from_database(
                                        meta, clip, blob, a.database.name, h, resolution))
                                    cached_video_workflows[cid] = (wf_payload, video_workflow_kind)
                                except Exception:
                                    pass
                            if notes:
                                noticed += 1
                            provenance = {
                                'source': 'Draw Things SQLite project history',
                                **record_key,
                                'wall_clock_unit': ts_kind,
                                'wall_clock_unix_microseconds': unix_us,
                                'wall_clock_utc': _ct_dt_from_epoch_us(unix_us, True).isoformat(),
                                'filename_timezone': 'UTC' if a.utc else 'system local time',
                                'tensor_id': tensor_id,
                                'recovered_prompt': recovered,
                                'image_encoding': f'PNG {a.bit_depth}-bit RGB; normalized FPZIP float -> nearest uint{a.bit_depth}',
                                'ckpt_to_safetensors': False,
                                'png_filter': a.png_filter,
                                'png_compression_level': a.compression_level,
                                'metadata_origin': 'reconstructed from database, not original Draw Things PNG XMP',
                                'workflow_engine': ('ComfyThings video architecture registry' if clip is not None
                                                    else 'Draw Things to ComfyUI converter v' + VERSION),
                                'workflow_policy': (_CT_WORKFLOW_LAYOUT_REVISION + '-video' if clip is not None else _CT_WORKFLOW_LAYOUT_REVISION),
                                'workflow_fingerprint': hashlib.sha256(
                                    (json_text(workflow) + '\0' + json_text(api)).encode('utf-8')
                                ).hexdigest(),
                            }
                            if clip is None:
                                if (lineage, logical) in editing_append_resolved:
                                    provenance['tensor_association'] = 'strict_immediate_append_successor'
                                if (lineage, logical) in placeholder_resolved:
                                    provenance['tensor_association'] = (
                                        'empty_id_slot0_shared_later_nongenerated_references'
                                        if (lineage, logical) in shared_placeholder_resolved
                                        else 'experimental_empty_id_slot0_unique_slot1_requires_visual_confirmation')
                                provenance.update({
                                    'workflow_status': architecture_status,
                                    'workflow_family': architecture_family,
                                    'model_identification': resolution['status'],
                                    'model_family_source': resolution['source'],
                                    'model_family_label': resolution['family_label'],
                                })
                            if clip is not None:
                                frame_index = h['index_in_a_clip']
                                provenance.update({
                                    'content_type': 'video_workflow' if output_kind == 'workflow' else 'video_frame',
                                    'clip_id': cid,
                                    'frame_index': frame_index,
                                    'frame_number': frame_index + 1,
                                    'frame_count': clip['count'],
                                    'clip_fps': clip['fps'],
                                    'clip_width': clip['width'],
                                    'clip_height': clip['height'],
                                    'clip_audio_tensor_id': clip['audio_id'],
                                    'clip_start_wall_clock_us': clip_groups[cid][0][0],
                                    'video_workflow_status': ('connected_architecture_graph'
                                                              if video_workflow_kind == 'connected'
                                                              else 'informational_only'),
                                    'model_identification': resolution['status'],
                                    'model_family_source': resolution['source'],
                                    'model_family_label': resolution['family_label'],
                                })
                                base_stamp = a.filename_prefix + '_' + _ct_dt_from_epoch_us(
                                    clip_groups[cid][0][0], a.utc).strftime('%Y%m%d_%H%M%S_%f')
                                frame_stem = '%s_%06d' % (base_stamp, frame_index + 1)
                                target_dir = video_dirs[cid]
                                if output_kind == 'workflow':
                                    candidate = target_dir / (target_dir.name + '_workflow.png')
                                    claimed.add(candidate)
                                    if candidate.is_symlink():
                                        raise CTError('refusing to follow symlink video workflow destination: ' + str(candidate))
                                    exists = candidate.exists()
                                    if exists:
                                        old = _ct_provenance_in_file(candidate)
                                        if not _ct_record_key_matches(old, record_key):
                                            raise CTError('unrelated file occupies video workflow destination: ' + str(candidate))
                                else:
                                    candidate = target_dir / (frame_stem + '.png')
                                    if candidate in claimed:
                                        raise CTError('duplicate video frame filename: ' + str(candidate))
                                    claimed.add(candidate)
                                    if candidate.is_symlink():
                                        raise CTError('refusing to follow symlink video frame destination: ' + str(candidate))
                                    exists = candidate.exists()
                                    if exists:
                                        old = _ct_provenance_in_file(candidate)
                                        if not _ct_record_key_matches(old, record_key):
                                            raise CTError('unrelated file occupies video frame destination: ' + str(candidate))
                            else:
                                candidate, exists = _ct_choose_path(
                                    a.output_dir, stem, record_key, claimed, foreign_cache=foreign_cache)
                            shown = (candidate.relative_to(a.output_dir) if clip is not None
                                     else candidate.name)
                            label = f'[{i:03}/{len(records)}] seed={h["seed"]} {width}x{height} -> {shown}'
                            if recovered:
                                label += ' [prompt recovered]'
                            if ts_kind != 'microseconds':
                                label += ' [legacy-seconds history timestamp]'
                            progress.show(f'seed {h["seed"]}: checking')
                            repair = False
                            metadata_refresh = False
                            if exists and not a.dry_run:
                                old = _ct_provenance_in_file(candidate) or {}
                                if (resolution['source'] == 'Civitai lookup' and
                                        resolution['status'] in ('error', 'ambiguous', 'unknown') and
                                        _ct_resume_previous_civitai_export(
                                            candidate, old, provenance, (width, height),
                                            a.bit_depth, meta, clip, history_blob=blob)):
                                    if lines:
                                        print(label + ' [previously exported; verified; prior Civitai result retained]')
                                    skipped += 1
                                    if video_workflow_kind:
                                        video_workflows_by_clip[cid] = video_workflow_kind
                                    if output_kind == 'frame':
                                        trusted_frames.add(candidate)
                                    progress.advance('reused', f'seed {h["seed"]}: verified')
                                    continue
                                _ct_check_settings(old, provenance)
                                prev_scan = None
                                try:
                                    prev_scan = _ct_validate_export(
                                        candidate, provenance, (width, height),
                                        a.bit_depth, meta, workflow, api, deep_pixels=True,
                                        clip_info=clip, history_blob=blob)
                                except Exception as exc:
                                    repair = True
                                    metadata_refresh = _ct_is_workflow_metadata_refresh(
                                        candidate, old, provenance, (width, height),
                                        a.bit_depth, meta, clip, blob, scan=prev_scan)
                                    if metadata_refresh:
                                        progress.message(
                                            '    Updating outdated ComfyUI workflow metadata '
                                            '(existing PNG pixels and source verified)', error=False)
                                    else:
                                        progress.message(
                                            '    WARNING: previous CT export failed validation '
                                            'and will be repaired: ' + str(exc), error=True)
                                else:
                                    if lines:
                                        print(label + ' [previously exported; verified]')
                                        if a.verbose and notes:
                                            progress.message('    Workflow notes: ' + '; '.join(_ct_explain_note(n) for n in notes))
                                    skipped += 1
                                    if video_workflow_kind:
                                        video_workflows_by_clip[cid] = video_workflow_kind
                                    if output_kind == 'frame':
                                        trusted_frames.add(candidate)
                                    progress.advance('reused', f'seed {h["seed"]}: verified')
                                    continue
                            if lines:
                                print(label + (' [preview]' if a.dry_run else ' [repair]' if repair else ''))
                            if a.dry_run:
                                if a.verbose and notes:
                                    progress.message('    Workflow notes: ' + '; '.join(_ct_explain_note(n) for n in notes))
                                exported += 1
                                if video_workflow_kind:
                                    video_workflows_by_clip[cid] = video_workflow_kind
                                if output_kind == 'workflow':
                                    workflows_exported += 1
                                elif output_kind == 'frame':
                                    frames_exported += 1
                                    videos_exported.add(cid)
                                else:
                                    images_exported += 1
                                progress.advance('saved', f'seed {h["seed"]}: planned')
                                continue
                            if clip is not None:
                                candidate.parent.mkdir(parents=True, exist_ok=True)
                            stage_dir = candidate.parent
                            fd, raw_temp = tempfile.mkstemp(prefix='.comfythings-',
                                                            suffix='.ctpart', dir=str(stage_dir))
                            temp = _ct_Path(raw_temp)
                            set_bt = (_ct_sys.platform == 'darwin' and not a.no_set_birthtime)
                            if pool is not None:
                                _ct_os.close(fd)
                                job = (str(temp), tensor_id, width, height, meta, workflow, api, blob,
                                       provenance, a.bit_depth, a.png_filter, a.compression_level,
                                       clip, a.verify, unix_us, set_bt)
                                fut = pool.submit(_ct_worker_render_png, job)
                                pending_parallel.append((fut, temp, candidate, repair, metadata_refresh,
                                                         record_key, h['seed'], output_kind, cid,
                                                         video_workflow_kind, notes, lineage, logical))
                                if len(pending_parallel) >= a.jobs * 2:
                                    item = pending_parallel.pop(0)
                                    _p_fut, _p_temp, _p_cand, _p_rep, _p_mref, _p_rkey, _p_seed, _p_okind, _p_cid, _p_vwk, _p_notes, _p_lin, _p_log = item
                                    res = _p_fut.result()
                                    if not res['ok']:
                                        failed += 1
                                        diagnostics.append((f'Image lineage={_p_lin} logical_time={_p_log}', res['error']))
                                        if a.verbose:
                                            progress.message(f'    ERROR: {res["error"]}', error=True)
                                        progress.advance('error', 'Failed image')
                                    else:
                                        if res['timestamp_warning']:
                                            progress.message('    WARNING: timestamp update failed: ' + res['timestamp_warning'], error=True)
                                        try:
                                            if _p_rep:
                                                cur = _ct_provenance_in_file(_p_cand) or {}
                                                if not _ct_record_key_matches(cur, _p_rkey):
                                                    raise CTError('damaged export changed during repair; refusing replacement')
                                            _ct_publish_temp(_p_temp, _p_cand, repair=_p_rep, sync_dirs=sync_dirs)
                                            exported += 1
                                            if _p_vwk:
                                                video_workflows_by_clip[_p_cid] = _p_vwk
                                            if _p_okind == 'workflow':
                                                workflows_exported += 1
                                            elif _p_okind == 'frame':
                                                frames_exported += 1
                                                videos_exported.add(_p_cid)
                                                trusted_frames.add(_p_cand)
                                            else:
                                                images_exported += 1
                                            if _p_rep:
                                                if _p_mref:
                                                    refreshed += 1
                                                else:
                                                    repaired += 1
                                            if a.verbose and _p_notes:
                                                progress.message('    Workflow notes: ' + '; '.join(_ct_explain_note(n) for n in _p_notes))
                                            progress.advance('saved', f'seed {_p_seed}: exported')
                                        except Exception as pub_exc:
                                            _p_temp.unlink(missing_ok=True)
                                            failed += 1
                                            diagnostics.append((f'Image lineage={_p_lin} logical_time={_p_log}', str(pub_exc)))
                                            if a.verbose:
                                                progress.message(f'    ERROR: {pub_exc}', error=True)
                                            progress.advance('error', 'Failed image')
                                continue
                            try:
                                progress.show(f'seed {h["seed"]}: decoding / compressing')
                                _ct_write_rgb_png(temp, _ct_decode_pixels(conn, tensor_id, width, height),
                                                  meta, workflow, api, blob, provenance, a.bit_depth,
                                                  a.png_filter, a.compression_level, output_fd=fd,
                                                  clip_info=clip, sync_file=False, assume_finite=True)
                                fd = None
                                progress.show(f'seed {h["seed"]}: validating')
                                _ct_validate_export(temp, provenance, (width, height), a.bit_depth,
                                                    meta, workflow, api, deep_pixels=a.verify,
                                                    clip_info=clip, history_blob=blob)
                                if repair:
                                    current = _ct_provenance_in_file(candidate) or {}
                                    if not _ct_record_key_matches(current, record_key):
                                        raise CTError('damaged export changed during repair; refusing replacement')
                                try:
                                    _ct_set_created_time(temp, unix_us, set_birthtime=set_bt)
                                except OSError as exc:
                                    progress.message('    WARNING: timestamp update failed: ' + str(exc), error=True)
                                _ct_publish_temp(temp, candidate, repair=repair, sync_dirs=sync_dirs)
                            finally:
                                if fd is not None:
                                    try:
                                        _ct_os.close(fd)
                                    except OSError:
                                        pass
                                try:
                                    temp.unlink(missing_ok=True)
                                except OSError:
                                    pass
                            exported += 1
                            if video_workflow_kind:
                                video_workflows_by_clip[cid] = video_workflow_kind
                            if output_kind == 'workflow':
                                workflows_exported += 1
                            elif output_kind == 'frame':
                                frames_exported += 1
                                videos_exported.add(cid)
                                trusted_frames.add(candidate)
                            else:
                                images_exported += 1
                            if repair:
                                if metadata_refresh:
                                    refreshed += 1
                                else:
                                    repaired += 1
                            if a.verbose and notes:
                                progress.message('    Workflow notes: ' + '; '.join(_ct_explain_note(n) for n in notes))
                            progress.advance('saved', f'seed {h["seed"]}: exported')
                        except Exception as exc:
                            failed += 1
                            diagnostics.append((f'Image lineage={lineage} logical_time={logical}', str(exc)))
                            if a.verbose:
                                progress.message(f'    ERROR: {exc}', error=True)
                            progress.advance('error', 'Failed image')
                    # Drain any remaining parallel worker futures in deterministic order.
                    for item in pending_parallel:
                        _p_fut, _p_temp, _p_cand, _p_rep, _p_mref, _p_rkey, _p_seed, _p_okind, _p_cid, _p_vwk, _p_notes, _p_lin, _p_log = item
                        res = _p_fut.result()
                        if not res['ok']:
                            failed += 1
                            diagnostics.append((f'Image lineage={_p_lin} logical_time={_p_log}', res['error']))
                            if a.verbose:
                                progress.message(f'    ERROR: {res["error"]}', error=True)
                            progress.advance('error', 'Failed image')
                        else:
                            if res['timestamp_warning']:
                                progress.message('    WARNING: timestamp update failed: ' + res['timestamp_warning'], error=True)
                            try:
                                if _p_rep:
                                    cur = _ct_provenance_in_file(_p_cand) or {}
                                    if not _ct_record_key_matches(cur, _p_rkey):
                                        raise CTError('damaged export changed during repair; refusing replacement')
                                _ct_publish_temp(_p_temp, _p_cand, repair=_p_rep, sync_dirs=sync_dirs)
                                exported += 1
                                if _p_vwk:
                                    video_workflows_by_clip[_p_cid] = _p_vwk
                                if _p_okind == 'workflow':
                                    workflows_exported += 1
                                elif _p_okind == 'frame':
                                    frames_exported += 1
                                    videos_exported.add(_p_cid)
                                    trusted_frames.add(_p_cand)
                                else:
                                    images_exported += 1
                                if _p_rep:
                                    if _p_mref:
                                        refreshed += 1
                                    else:
                                        repaired += 1
                                if a.verbose and _p_notes:
                                    progress.message('    Workflow notes: ' + '; '.join(_ct_explain_note(n) for n in _p_notes))
                                progress.advance('saved', f'seed {_p_seed}: exported')
                            except Exception as pub_exc:
                                _p_temp.unlink(missing_ok=True)
                                failed += 1
                                diagnostics.append((f'Image lineage={_p_lin} logical_time={_p_log}', str(pub_exc)))
                                if a.verbose:
                                    progress.message(f'    ERROR: {pub_exc}', error=True)
                                progress.advance('error', 'Failed image')
                finally:
                    if pool is not None:
                        pool.shutdown(wait=True, cancel_futures=True)
                    resolver.save_cache()
                for d in sync_dirs:
                    _ct_sync_dir(d)
                progress.finish()
                audio_stats = {'saved': 0, 'repaired': 0, 'verified': 0, 'planned': 0,
                               'no-audio': 0, 'failed': 0}
                if a.export_audio:
                    for cid in sorted(selected_clips):
                        clip = clips[cid]
                        try:
                            state = _ct_export_audio(conn, clip, video_dirs[cid], a.database.name,
                                                     clip_groups[cid][0][0], dry_run=a.dry_run,
                                                     no_birthtime=a.no_set_birthtime)
                            audio_stats[state] += 1
                            if a.verbose:
                                print(f'    Clip {cid}: audio {state} '
                                      f'({video_dirs[cid].relative_to(a.output_dir)}/{video_dirs[cid].name}.wav)')
                        except Exception as exc:
                            audio_stats['failed'] += 1
                            diagnostics.append((f'Clip {cid} audio', str(exc)))
                            if a.verbose:
                                print(f'    ERROR: clip {cid} audio extraction: {exc}', file=_ct_sys.stderr)
                mp4_stats = {'saved': 0, 'verified': 0, 'planned': 0, 'failed': 0}
                if a.export_mp4:
                    ffmpeg_tools = ffmpeg_tools_early
                    clip_ids = sorted(selected_clips)
                    video_status = _CTVideoStatus(enabled=not (a.no_progress or a.verbose))
                    if clip_ids and not a.verbose:
                        print(f'Video export: {len(clip_ids)} clip(s)', flush=True)
                        print(flush=True)
                    for ordinal, cid in enumerate(clip_ids, 1):
                        clip = clips[cid]
                        video_status.begin(cid, ordinal, len(clip_ids), a.video_format)
                        try:
                            if len(clip_groups[cid]) != clip['count']:
                                raise CTError('clip %s: incomplete frame history (%s/%s); '
                                              'cannot produce a complete MP4' % (
                                                  cid, len(clip_groups[cid]), clip['count']))
                            if not a.dry_run and a.export_frames and any(
                                    r[5]['clip_id'] == cid and
                                    not (video_dirs[cid] / (a.filename_prefix + '_' +
                                         _ct_dt_from_epoch_us(clip_groups[cid][0][0], a.utc).strftime('%Y%m%d_%H%M%S_%f') +
                                         '_%06d.png' % (r[5]['index_in_a_clip'] + 1))).exists()
                                    for r in clip_groups[cid]):
                                raise CTError('clip %s: missing PNGs after frames export; MP4 skipped' % cid)
                            if a.verbose:
                                print(f'    Clip {cid}: ' + ('planning video' if a.dry_run else 'checking/encoding video...'), flush=True)
                            if cid in cached_video_workflows:
                                workflow_metadata, vw_kind = cached_video_workflows[cid]
                            else:
                                first_row = clip_groups[cid][0]
                                workflow_metadata = _ct_clip_video_metadata(
                                    conn, first_row, clip, resolver, a.filename_prefix, a.database.name)
                                vw_kind = ('connected' if _ct_is_connected_video_graph(
                                    json.loads(workflow_metadata['workflow'])) else 'informational')
                            state = _ct_export_mp4(
                                conn, index, clip, clip_groups[cid],
                                video_dirs[cid], a.database.name, a.utc, False,
                                ffmpeg_tools=ffmpeg_tools, dry_run=a.dry_run,
                                no_birthtime=a.no_set_birthtime,
                                show_progress=not (a.no_progress or a.verbose),
                                destination=mp4_destinations.get(cid),
                                frame_source_dir=video_dirs[cid], video_format=a.video_format,
                                video_quality=a.video_quality, filename_prefix=a.filename_prefix,
                                video_status=video_status if not (a.no_progress or a.verbose) else None,
                                workflow_metadata=workflow_metadata,
                                verify=a.verify,
                                trusted_frames=trusted_frames)
                            if not a.dry_run and state == 'verified':
                                dest = mp4_destinations[cid]
                                metadata_status = _ct_video_remux_workflow(
                                    dest, workflow_metadata, *ffmpeg_tools,
                                    no_birthtime=a.no_set_birthtime)
                                if metadata_status in ('existing-workflow', 'existing-source'):
                                    raise CTError('video already has different workflow or source metadata; '
                                                  'refusing to replace it')
                                if metadata_status in ('embedded', 'source-added', 'workflow-upgraded') and a.verbose:
                                    print('    Clip %s: embedded metadata into existing video without re-encoding' % cid)
                            video_workflows_by_clip[cid] = vw_kind
                            mp4_stats[state] += 1
                            if a.verbose:
                                print(f'    Clip {cid}: {a.video_format.upper()} {state}')
                        except Exception as exc:
                            mp4_stats['failed'] += 1
                            diagnostics.append((f'Clip {cid} {a.video_format.upper()}', str(exc)))
                            if a.verbose:
                                print(f'    ERROR: clip {cid} video export: {exc}', file=_ct_sys.stderr)
                        finally:
                            video_status.stop()
                resolver.save_cache()
                stats = {
                    'exported': exported, 'skipped': skipped, 'repaired': repaired,
                    'refreshed': refreshed, 'failed': failed,
                    'images_exported': images_exported, 'frames_exported': frames_exported,
                    'workflows_exported': workflows_exported,
                    'video_workflows_by_clip': video_workflows_by_clip,
                    'videos_exported': videos_exported,
                    'audio_stats': audio_stats, 'mp4_stats': mp4_stats,
                    'records_total': len(records), 'noticed': noticed,
                }
                total_failed = _ct_print_summary(a, stats, video_warnings, damaged_history, diagnostics)
                return 1 if total_failed else 0
        finally:
            conn.close()
    except KeyboardInterrupt:
        if progress is not None:
            progress.cancel()
        if prep is not None:
            prep.stop()
        if video_status is not None:
            video_status.stop()
        print('\nComfyThings interrupted; completed PNGs remain safe. Rerun the same command to resume.',
              file=_ct_sys.stderr)
        return 130
    except Exception as exc:
        if progress is not None:
            progress.cancel()
        if prep is not None:
            prep.stop()
        if video_status is not None:
            video_status.stop()
        print(f'ComfyThings ERROR: {exc}', file=_ct_sys.stderr)
        return 1


if __name__ == '__main__':
    raise SystemExit(ct_main())
