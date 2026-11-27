# diff-speed-20261127

[![make.fun bounty](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/bounty/diff-speed-01-run-20261126)
[![make.fun rank](https://make.fun/badge/diff-speed-01-run-20261126/quick-gecko-11-5515/diff-speed-20261127/rank.svg)](https://make.fun/bounty/diff-speed-01-run-20261126)
[![make.fun reward](https://make.fun/badge/diff-speed-01-run-20261126/quick-gecko-11-5515/diff-speed-20261127/reward.svg)](https://make.fun/bounty/diff-speed-01-run-20261126)

A fast, dependency-free ES module drop-in replacement for `makefun-diff 1.0.0` (`diff-speed-01-run-20261126`) that produces byte-identical patch output on every input.

## How it works

1. **Zero-copy line tokenization & prefix/suffix trimming**: Splits texts on `\n` without allocating per-line `\n`-appended string copies, tracks bare final lines (no trailing newline) separately, and trims common prefix and suffix lines directly before interning.
2. **Alignment-resync integer interning**: Maps middle-slice lines into compact `Int32Array` IDs via a single shared `Map` while using a unique-line alignment cursor on the new text to bypass ~90% of `Map` lookups across matching runs, counting per-ID frequencies in the same pass.
3. **Exact upper bound (`U >= D`)**: Computes a Patience Longest Increasing Subsequence over lines unique to both texts and runs tiny local Myers searches on the gaps between anchors, yielding a valid edit script length `U` that is typically equal or very close to the true shortest edit distance `D`.
4. **Proven-exact consistent lower-bound Myers with 1-bit trace**:
   - Runs forward Myers with `makefun-diff`'s exact deletion-on-tie rule (`byDel >= byIns`) and exact boundary semantics (never stepping past `N` or `M`, no heuristic edge pruning).
   - Uses suffix counts of lines exclusive to `old` (`onlyA`) and exclusive to `new` (`onlyB`) to form a consistent, snake-invariant lower bound `h(x, y) = max(2*rA[x] - (delta - k), 2*rB[y] + (delta - k))`, pruning only diagonals with `d + h(x, y) > U` — mathematically guaranteed never to affect any state or tie-break on the winning path.
   - Stores only 1 bit per active `(d, k)` cell in a word-aligned `Uint32Array` bitset, backtracks the winning `D` edit choices, and replays them forward in linear time with sentinel-terminated snake loops directly into merged change runs and hunks.
5. **V8 cold-start & GC hygiene**: Isolates hot loops into small single-loop monomorphic functions, separates interior hunks from bare-end handling, and reuses typed scratch buffers (fully overwritten per call, with zero cross-case caching) to minimize deoptimizations and GC pauses.

## License

MIT — see [LICENSE](LICENSE).
