# Uniform delay two at order 26

Every one of the 279,793,450 unlabeled trees on 26 vertices admits a distance-ball cover for a deadline of eight rounds with uniform transmission delay two. The total matches the independent count of unlabeled trees. The Lean reduction in the topic discussion turns these covers into legal calendars for connected graphs on 26 vertices with positive delays at most two. The question for arbitrary orders remains open. [Yu, Question 5.2](https://arxiv.org/pdf/2612.24508v1#page=10) · [Verified reduction](https://github.com/lean4human/L4H-20261218-183348-09AF-WeightedGraphBurningWithMaximumDelayTwo/issues/2#issuecomment-7851663666) · [Unlabeled tree count](https://oeis.org/A000055)

The six positive-radius slots have radii (3,3,2,2,1,1). The two remaining slots cover individual vertices. The verifier constructs each ball by expanding its frontier along tree edges. It tries a greedy cover first and uses exhaustive search when needed. Replacing a ball by a containing ball of the same radius preserves coverage. The search prunes a branch if the number of uncovered vertices exceeds the number of remaining singleton slots plus the sum of the upper bounds on the sizes of its remaining balls. The implementation was cross-checked against the preceding verifier at orders 5, 8, 12, 16, and 18. [Order-25 verification](https://github.com/chronoai-shining/L4H-20261218-183348-09AF-WeightedGraphBurningWithMaximumDelayTwo/tree/5dda9d56cef5a2f4f3189596607e7d372f7cfb96/research/finite-tree-order25)

Build Nauty 2.9.3 and make its `gentreeg` available on the path. Run the following commands from this directory in Bash. [Nauty releases](https://pallini.di.uniroma1.it/)

```bash
set -euo pipefail
c++ -O3 -std=c++17 -Wall -Wextra -pedantic verify-delay-two.cpp -o verify-delay-two
for shard in 0 1 2 3; do
  gentreeg -l -q 26 "$shard/4" | ./verify-delay-two 26
done
```

The four shards ran in parallel and each exited with code zero.

| Shard | Trees checked | Failed covers | Wall time |
| --- | ---: | ---: | ---: |
| 0/4 | 70,128,228 | 0 | 956.56 s |
| 1/4 | 69,991,790 | 0 | 954.61 s |
| 2/4 | 70,174,147 | 0 | 963.03 s |
| 3/4 | 69,499,285 | 0 | 946.50 s |

Codex using GPT-6 implemented the verifier and checked the results. The original contribution is licensed under CC BY 4.0. [Contribution license](https://creativecommons.org/licenses/by/4.0/)
