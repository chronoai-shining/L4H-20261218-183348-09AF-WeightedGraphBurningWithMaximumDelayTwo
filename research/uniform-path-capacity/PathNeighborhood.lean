import PathCapacity

namespace YuWeightedBurning

open SimpleGraph

/-- A short-distance neighborhood of a path can be burned by shifting the exact path deadline.
The reserved rounds allow one direct ignition per listed exception. -/
theorem burn_path_neighborhood {V : Type*} (G : SimpleGraph V) (w : V → ℕ)
    {W k d m : ℕ} (hW : 0 < W) (hw : ∀ v, w v ≤ W)
    (hm : 0 < m) (hcap : m ≤ capacity W k)
    (spine : pathGraph m →g G) (exceptions : List V) (hcount : exceptions.length ≤ W * d)
    (hnear : ∀ v, v ∈ exceptions ∨ ∃ i : Fin m, ∃ walk : G.Walk (spine i) v, walk.length ≤ d) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S (k + W * d) := by
  classical
  have hnonempty : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hpath := (path_completion_iff_capacity hm hW (pathGraph m)
    (fun _ _ h => pathGraph_adj.mpr (Or.inl h))
    (fun _ _ h => by rcases pathGraph_adj.mp h with h | h <;> omega)).2 hcap
  obtain ⟨center, hcenter⟩ := (uniform_cover_iff (G := pathGraph m) W k).mp hpath
  let S : Calendar V := fun i => if i < k then some (spine (center i)) else exceptions[i-k]?
  apply reduce_uniform (G := G) (H := G) le_rfl hw
  refine ⟨S, fun v => ?_⟩
  rcases hnear v with hlisted | ⟨pos, tailWalk, htail⟩
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hlisted
    have hjlt := (List.getElem?_eq_some_iff.mp hj).choose
    apply ActiveBy.source (t := k + j)
    · simpa [S] using hj
    · omega
  · obtain ⟨i, pathWalk, hp⟩ := hcenter pos
    let reached := (pathWalk.map spine).append tailWalk
    have hl : reached.length = pathWalk.length + tailWalk.length := by
      simp [reached]
    have hi : S i = some (spine (center i)) := by simp [S, i.isLt]
    apply active_mono_time (reach_by_walk hi reached)
    rw [hl, Nat.mul_add]
    have ht := Nat.mul_le_mul_left W htail
    omega

/-- An equivalent numerical sufficient condition with the exact path capacity expanded. -/
theorem burn_path_neighborhood_of_remainder {V : Type*} (G : SimpleGraph V) (w : V → ℕ)
    {W k d m : ℕ} (hW : 0 < W) (hw : ∀ v, w v ≤ W)
    (hm : 0 < m) (hcap : W * m ≤ k*k + (k % W) * (W - k % W))
    (spine : pathGraph m →g G) (exceptions : List V) (hcount : exceptions.length ≤ W * d)
    (hnear : ∀ v, v ∈ exceptions ∨ ∃ i : Fin m, ∃ walk : G.Walk (spine i) v, walk.length ≤ d) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S (k + W * d) := by
  rw [← capacity_remainder W k hW] at hcap
  exact burn_path_neighborhood G w hW hw hm (Nat.le_of_mul_le_mul_left hcap hW) spine exceptions hcount hnear

end YuWeightedBurning

#print axioms YuWeightedBurning.burn_path_neighborhood
#print axioms YuWeightedBurning.burn_path_neighborhood_of_remainder
