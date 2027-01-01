"""Propose ranks for one-time result slots in the projected Rust verifier.

Lean checks every normal edge and every recorded site independently.
An unmarked cycle has constant rank. A site that saves a result must
strictly increase the rank before its next block.
"""
from collections import deque

from . import mir
from .project import normal, reachable, require


def ranks(edges, writers):
    """Compute the maximum number of earlier writes on each path."""
    require(writers.keys() <= edges.keys(), "missing writer block")
    require(len(set(writers.values())) == len(writers), "duplicate writer")
    bound = len(writers)
    incoming = {i: 0 for i in edges}
    todo = deque(edges)
    while todo:
        src = todo.popleft()
        out = incoming[src] + int(src in writers)
        require(out <= bound, "result write in loop", src)
        for dst in edges[src]:
            if incoming[dst] < out:
                incoming[dst] = out
                todo.append(dst)
    return incoming, {letter: incoming[i] for i, letter in writers.items()}


def pack(values):
    require(all(0 <= n < 256 for n in values.values()), "rank does not fit")
    return sum(n << (8 * i) for i, n in values.items())


def generate(parts):
    """Use one byte per block and per site label. Missing entries read as zero."""
    rows = []
    for f, _, _, selected, _, args, _ in parts:
        edges = {i: normal(f.blocks[i]["terminator"]["kind"]) for i in reachable(f)}
        writers = {i: letter for i, (_, letter, _, _) in selected.items()
                   if args[i][1] is not None}
        blocks, sites = ranks(edges, writers)
        rows.append((pack(blocks), pack(sites)))
    out = ["module", f"public import {mir.NS}.Blocks", "",
           "@[expose] public section",
           "-- Generated from release ULLBC by scripts/check-hayate-source.py.",
           f"namespace {mir.NS}", ""]
    for column, name in enumerate(("blockRanks", "siteRanks")):
        out.append(f"def {name} : Nat → Nat")
        out.extend(f"  | {i} => 0x{row[column]:x}" for i, row in enumerate(rows) if row[column])
        out.extend(["  | _ => 0", ""])
    out.append(f"end {mir.NS}")
    return "\n".join(out) + "\n"
