import ManyPathDeadline
import TwoPathCover

open scoped BigOperators

namespace ManyPathPacking

theorem ceilingOfDisjointPaths {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} {r : ℕ} (hr : 0 < r) (delays : ∀ v, w v ≤ 2)
    {start finish : Fin r → V} (path : ∀ bin, G.Walk (start bin) (finish bin))
    (simple : ∀ bin, (path bin).IsPath)
    (distinct : ∀ i j, i ≠ j → ∀ v, v ∈ (path i).support → v ∉ (path j).support)
    (covers : ∀ v, ∃ bin, v ∈ (path bin).support) :
    let k := ⌈Real.sqrt ((Fintype.card V : ℝ) * 2)⌉₊
    4*r ≤ k → 2 * Fintype.card V + 2 * spare r ≤ k ^ 2 + k % 2 →
    ∃ S : YuWeightedBurning.Calendar V, YuWeightedBurning.Legal G w S ∧
      YuWeightedBurning.Completes G w S k := by
  let lengths (bin : Fin r) := (path bin).length + 1
  let position (point : Σ bin : Fin r, Fin (lengths bin)) : V :=
    (path point.1).getVert point.2.val
  have injective : Function.Injective position := by
    intro a b same
    rcases a with ⟨a, i⟩
    rcases b with ⟨b, j⟩
    change (path a).getVert i.val = (path b).getVert j.val at same
    have ab : a = b := by
      by_contra diff
      exact distinct a b diff _ ((path a).getVert_mem_support i.val)
        (same.symm ▸ (path b).getVert_mem_support j.val)
    subst b
    have hi : i.val ≤ (path a).length := Nat.lt_succ_iff.mp i.isLt
    have hj : j.val ≤ (path a).length := Nat.lt_succ_iff.mp j.isLt
    have ij : i = j := Fin.ext ((simple a).getVert_injOn hi hj same)
    rw [ij]
  have lengthSum : (∑ bin, lengths bin) ≤ Fintype.card V := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_le_of_injective position injective
  apply calendarForCoveringWalksByDeadline hr (fun bin => (path bin).getVert) lengths
      (fun bin => YuWeightedBurning.walk_steps (path bin)) delays ?_ (fun _ => by simp [lengths]) lengthSum
  intro v
  obtain ⟨bin, hb⟩ := covers v
  obtain ⟨j, hj, hv⟩ := YuWeightedBurning.index_of_mem_support (path bin) hb
  exact ⟨bin, j, hj, hv⟩

#print axioms ceilingOfDisjointPaths

end ManyPathPacking
