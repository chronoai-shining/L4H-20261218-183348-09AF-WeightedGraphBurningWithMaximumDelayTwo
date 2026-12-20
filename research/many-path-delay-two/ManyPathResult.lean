import ManyPathPacking

open scoped BigOperators

namespace ManyPathPacking

open FourPathPacking

def spare (r : ℕ) : ℕ := (r - 1) * (4 * r)

theorem enoughAfterBase {k r : ℕ} (hk : 4*r ≤ k) :
    r * width k + spare r < capacity (k+1) := by
  let j := k / 2
  have hj : 2*r ≤ j := by dsimp [j]; omega
  have hcase : k = 2*j ∨ k = 2*j+1 := by dsimp [j]; omega
  have hspare : spare r ≤ 2*r*j := by
    unfold spare
    have hm := Nat.mul_le_mul (Nat.sub_le r 1) (show 4*r ≤ 2*j by omega)
    nlinarith
  have hquad : 4*r*j ≤ 2*j^2 := by
    have hm := Nat.mul_le_mul_right (2*j) hj
    nlinarith
  rcases hcase with he | he
  · rw [he, capacity_odd]
    have hwidth : width (2*j) = 2*j+1 := by unfold width; omega
    rw [hwidth]
    nlinarith
  · rw [he, show 2*j+1+1 = 2*(j+1) by omega, capacity_even]
    have hwidth : width (2*j+1) = 2*j+1 := by unfold width; omega
    rw [hwidth]
    nlinarith

theorem fitAtSpare {r : ℕ} (hr : 0 < r) (k : ℕ) (hk : 4*r ≤ k)
    (demand : Fin r → ℕ) (positive : ∀ i, 1 ≤ demand i)
    (exactTotal : (∑ i, demand i) + spare r = capacity k) : Fits k demand := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  revert demand
  induction k, hk using Nat.le_induction with
  | base =>
    intro demand _ exactTotal
    refine greedyFits (4*r) (4*r+1) (fun j hj => ?_) demand ?_
    · unfold width
      omega
    · have active : activeCount demand ≤ r := by
        simpa [activeCount] using
          (Finset.card_filter_le (s := (Finset.univ : Finset (Fin r))) (p := fun i => 0 < demand i))
      have hreserve := Nat.mul_le_mul_right (4*r) (Nat.sub_le_sub_right active 1)
      unfold spare at exactTotal
      rw [Nat.add_sub_cancel]
      omega
  | succ k hk ih =>
    intro demand positive exactTotal
    obtain ⟨bin, hbin⟩ : ∃ bin, width k < demand bin := by
      by_contra! missing
      have hsum : (∑ i, demand i) ≤ ∑ _ : Fin r, width k :=
        Finset.sum_le_sum fun i _ => missing i
      simp at hsum
      have enough := enoughAfterBase hk
      omega
    apply placeSlot bin
    apply ih
    · intro i
      by_cases e : i = bin
      · subst i
        simp only [Function.update_self]
        omega
      · simpa [Function.update_of_ne e] using positive i
    · have split := sum_update_sub_add demand bin (width k)
      rw [Nat.min_eq_right hbin.le] at split
      rw [capacity_succ] at exactTotal
      omega

theorem fitWithSpare {r : ℕ} (hr : 0 < r) (k : ℕ) (hk : 4*r ≤ k)
    (demand : Fin r → ℕ) (positive : ∀ i, 1 ≤ demand i)
    (total : (∑ i, demand i) + spare r ≤ capacity k) : Fits k demand := by
  let bin : Fin r := ⟨0, hr⟩
  let extra := capacity k - ((∑ i, demand i) + spare r)
  let padded := Function.update demand bin (demand bin + extra)
  have point (i : Fin r) : demand i ≤ padded i := by
    by_cases hi : i = bin
    · subst i
      simp [padded]
    · simp [padded, Function.update_of_ne hi]
  have newSum : (∑ i, padded i) = (∑ i, demand i) + extra := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ bin),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ bin)]
    have eq : (∑ i ∈ Finset.univ.erase bin, padded i) = ∑ i ∈ Finset.univ.erase bin, demand i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [padded, Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [eq]
    simp [padded, add_assoc]
  obtain ⟨assign, covers⟩ := fitAtSpare hr k hk padded
    (fun i => (positive i).trans (point i)) (by rw [newSum]; dsimp [extra]; omega)
  exact ⟨assign, fun i => (point i).trans (covers i)⟩

#print axioms fitWithSpare

end ManyPathPacking
