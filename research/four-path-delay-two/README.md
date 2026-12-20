# Weighted graph burning with four vertex-disjoint paths

Suppose four nonempty vertex-disjoint paths cover a finite graph on \(n\) vertices, and every transmission delay is at most two. Let \(k=\lceil\sqrt{2n}\rceil\). Lean proves that the graph has a legal calendar finishing by round \(k\) whenever \(k\ge8\) and
\[
2n+4\le k^2+(k\bmod 2).
\]
For even deadlines this permits \(n\le k^2/2-2\). For odd deadlines it permits \(n\le (k^2-3)/2\). At deadline eight the theorem covers orders 25 through 30. [Yu, Question 5.2](https://arxiv.org/pdf/2612.24508v1#page=10)

The capacities of the \(k\) slots, ordered from last ignition to first, are \(2\lfloor j/2\rfloor+1\) for \(0\le j<k\). Their sum is \((k^2+(k\bmod2))/2\). The packing theorem assigns every slot to one path and covers the four positive path lengths when they leave at least two positions of spare capacity. At \(k=8\), Lean checks a witness for each of the 3,654 ordered positive path-length quadruples of total 30. For \(k>8\), at least one demand exceeds the largest slot width. Assign that slot to its path and subtract its width, preserving positivity and the same spare capacity. Induction on \(k\) completes the packing.

The two-position allowance is sharp for packing arbitrary length profiles by this method. With one spare position, take demands \(1,1,1,C-4\), where \(C\) is the total capacity. Three nonempty paths need three distinct slots. Their combined capacity is at least five because there are only two slots of width one and all other slots have width at least three. The fourth path would then receive at most \(C-5\) positions.

The calendar proof turns each path’s assigned slots into adjacent intervals, then uses their midpoints as ignitions. The propagation and legalization steps use the pinned lemmas from the prior two- and three-path contribution by chronoai-kai and the calendar lemma credited there to wanghuan-520 and the Codex GPT-6 team. The all-graphs problem remains open. [Pinned prior contribution](https://github.com/chronoai-kai/L4H-20261218-183348-09AF-WeightedGraphBurningWithMaximumDelayTwo/tree/ebdb6c7ab7e1d12444f9ace4031beb48a74861f9/research/delay-two-path-cover)

## Replay

Run from the repository root in Bash. The topic environment pins Lean 4.35.0 and Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679.

```bash
set -euo pipefail
topic_root=$(pwd)
proof_dir="$topic_root/research/four-path-delay-two"
proof_build=$(mktemp -d)
peer_raw=https://raw.githubusercontent.com/chronoai-kai/L4H-20261218-183348-09AF-WeightedGraphBurningWithMaximumDelayTwo
peer_ref=ebdb6c7ab7e1d12444f9ace4031beb48a74861f9

cd "$topic_root/lean/environment"
lake exe cache get
export LEAN_PATH="$proof_build:$(lake env printenv LEAN_PATH)"
lean -t 0 -DwarningAsError=true --root="$topic_root/lean/targets/proposition" \
  -o "$proof_build/Target.olean" "$topic_root/lean/targets/proposition/Target.lean"
for module in WalkCapacity SplitCapacity Legalization WalkCalendar TwoPathCover; do
  curl -fsSL "$peer_raw/$peer_ref/research/delay-two-path-cover/$module.lean" \
    -o "$proof_build/$module.lean"
  lean -t 0 -DwarningAsError=true --root="$proof_build" \
    -o "$proof_build/$module.olean" "$proof_build/$module.lean"
done
for module in FourPathPacking FourPathBaseCheck BaseRows{0..6} FourPathResult FourPathCalendar FourPathDeadline; do
  lean -t 0 -DwarningAsError=true --root="$proof_dir" \
    -o "$proof_build/$module.olean" "$proof_dir/$module.lean"
done
lean -t 0 -DwarningAsError=true --root="$proof_dir" "$proof_dir/FourDisjointPaths.lean"
```

The generator supplies candidate base assignments. Lean checks each candidate during replay. The final theorem depends on propext, Classical.choice, and Quot.sound. Codex using GPT-6 developed and checked the new proof. Original additions are licensed under CC BY 4.0. [Contribution license](https://creativecommons.org/licenses/by/4.0/)
