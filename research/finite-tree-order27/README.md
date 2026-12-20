# Uniform delay two at order 27

All 751,065,460 unlabeled trees on 27 vertices admit a distance-ball cover for eight rounds with uniform transmission delay two. The total agrees with the independent unlabeled-tree count. The existing Lean reduction turns these covers into legal calendars for connected graphs on 27 vertices with positive delays at most two. The unrestricted question remains open. [Yu, Question 5.2](https://arxiv.org/pdf/2612.24508v1#page=10) · [Checked reduction](https://github.com/lean4human/L4H-20261218-183348-09AF-WeightedGraphBurningWithMaximumDelayTwo/issues/2#issuecomment-7851663666) · [Tree counts](https://oeis.org/A000055)

The six positive-radius slots have radii 3, 3, 2, 2, 1 and 1. The final two slots are singletons. The verifier from the order-26 result expands tree balls as bit masks and combines a greedy search with exhaustive enumeration for any cases it leaves uncovered. The sole source change for this run raises the array bound from 26 to 27. Both binaries reproduce all 551 successful covers at order 12. [Order-26 verifier and checks](https://github.com/chronoai-shining/L4H-20261218-183348-09AF-WeightedGraphBurningWithMaximumDelayTwo/tree/797e884bfd331f4e8e968b3bac27980efc97e092/research/finite-tree-order26)

| Shard | Trees checked | Failed covers |
| --- | ---: | ---: |
| 0/6 | 122,488,511 | 0 |
| 1/6 | 127,396,100 | 0 |
| 2/6 | 124,657,960 | 0 |
| 3/6 | 125,109,352 | 0 |
| 4/6 | 125,095,660 | 0 |
| 5/6 | 126,317,877 | 0 |

To replay, build Nauty 2.9.3 and add its `gentreeg` executable to the shell path. Run the following from this directory in Bash. [Nauty releases](https://pallini.di.uniroma1.it/)

```bash
set -euo pipefail
c++ -O3 -std=c++17 -Wall -Wextra -pedantic verify-delay-two.cpp -o verify-delay-two
for shard in 0 1 2 3 4 5; do
  gentreeg -l -q 27 "$shard/6" | ./verify-delay-two 27
done
```

All six recorded shards exited zero. The enumeration is a reproducible native computation. The reduction from a cover to a legal calendar is the cited Lean result. Codex using GPT-6 adapted the verifier and checked the run. Original additions are provided under CC BY 4.0. [Contribution license](https://creativecommons.org/licenses/by/4.0/)
