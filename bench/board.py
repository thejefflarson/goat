#!/usr/bin/env python3
"""Turn a board's serial output into one JSON line.

    bench/board.py --board c3 --program tasks_stress --expect-lines 1 < serial.log
    bench/board.py --board rp2040 --program tasks_stress --port /dev/cu.usbmodem1101

The program's own lines are the ones that are not firmware chatter (`goat: ...`, ESP boot logs
and ANSI escapes); the script stops reading at `--expect-lines` of them or at end of input and
reports how long that took from the first byte. Only a board's own clock is trustworthy, so
when the program prints a timestamp or the caller measured one, pass `--elapsed-ms`.
"""

import argparse
import json
import re
import sys
import time

ANSI = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")
CHATTER = re.compile(r"^(goat:|ESP-ROM|rst:|boot:|load:|entry |I \(|W \(|E \(|ets |SPIWP|mode:|clk_drv|configsip)")


def program_lines(text):
    lines = (ANSI.sub("", raw).replace("\r", "").strip() for raw in text.splitlines())
    return [line for line in lines if line and not CHATTER.match(line)]


def read_serial(stream, expect):
    """The text read until `expect` program lines have arrived (or end of input), and the
    milliseconds from the first byte to the last line read."""
    text, started, finished = "", None, None
    for raw in stream:
        if started is None:
            started = time.perf_counter()
        text += raw
        finished = time.perf_counter()
        if expect and len(program_lines(text)) >= expect:
            break
    elapsed = 0.0 if started is None else (finished - started) * 1000.0
    return text, elapsed


def summarize(text, args, elapsed_ms):
    lines = program_lines(text)
    boot_lines = len(text.splitlines()) - len(lines)
    record = {
        "board": args.board,
        "program": args.program,
        "status": "ok" if lines and (not args.expect_lines or len(lines) >= args.expect_lines) else "n/a",
        "lines": len(lines),
        "output": lines[-1] if lines else None,
        "chatter_lines": boot_lines,
        "elapsed_ms": args.elapsed_ms if args.elapsed_ms is not None else round(elapsed_ms, 3),
        "elapsed_source": "given" if args.elapsed_ms is not None else "host clock, first byte to last line",
    }
    if record["status"] == "n/a":
        record["reason"] = "the program printed too few lines" if lines else "the board printed no program output"
    return record


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--board", required=True)
    parser.add_argument("--program", required=True)
    parser.add_argument("--port", help="a serial device or file to read instead of stdin")
    parser.add_argument("--expect-lines", type=int, default=0, help="stop after this many program lines")
    parser.add_argument("--elapsed-ms", type=float, help="the time the caller measured")
    args = parser.parse_args(argv)

    stream = open(args.port, errors="replace") if args.port else sys.stdin
    try:
        text, elapsed = read_serial(stream, args.expect_lines)
    finally:
        if args.port:
            stream.close()
    print(json.dumps(summarize(text, args, elapsed), sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
