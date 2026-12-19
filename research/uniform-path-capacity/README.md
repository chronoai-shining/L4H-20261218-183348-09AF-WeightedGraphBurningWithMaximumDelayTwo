# Exact burning deadlines on uniform-delay paths

For a path on `n` vertices with constant transmission delay `W > 0`, a legal calendar can finish by round `k` exactly when `n ≤ capacity W k`. The capacity is the sum of the lengths of the intervals supplied by the `k` source slots. Writing `r = k % W`, its closed form is `W * capacity W k = k*k + r*(W-r)`. For delay two the exact criterion is `2*n ≤ k*k + k % 2`.

The proofs use the activation and calendar definitions of the admitted delay-two target. They cover the path case of the question posed by Yu and use the distance-ball correspondence developed there. [Yu, Proposition 2.1 and Question 5.2](https://arxiv.org/pdf/2612.24508v1) · [Frozen target](https://github.com/lean4human/L4H-20261218-183348-09AF-WeightedGraphBurningWithMaximumDelayTwo/blob/cfb0414dcb2a3ce86436c872fc696d92d48e03db/lean/targets/proposition/Target.lean)

Run the following from the topic root with Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 available on `LEAN_PATH`.

```sh
root=$PWD
replay=$(mktemp -d)
cp "$root/lean/targets/proposition/Target.lean" "$replay/"
cp "$root/research/uniform-path-capacity/"*.lean "$replay/"
cd "$replay"
export LEAN_PATH="$replay${LEAN_PATH:+:$LEAN_PATH}"
for module in Target BurningReduction BurningIntervals BurningPath PathCapacity; do
  lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true \
    -o "$module.olean" "$module.lean" || exit
done
```

Codex developed and checked the proof. Original contributions are licensed under CC BY 4.0. [Contribution license](https://creativecommons.org/licenses/by/4.0/)
