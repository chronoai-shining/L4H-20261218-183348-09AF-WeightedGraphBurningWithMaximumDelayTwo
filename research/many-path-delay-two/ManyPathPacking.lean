import FourPathPacking

open scoped BigOperators

namespace ManyPathPacking

open FourPathPacking

def Fits (k : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (demand : ι → ℕ) : Prop :=
  ∃ assign : Fin k → ι, ∀ i, demand i ≤
    ∑ j : Fin k, if assign j = i then width j.val else 0

def activeCount {ι : Type*} [Fintype ι] (demand : ι → ℕ) : ℕ :=
  (Finset.univ.filter fun i => 0 < demand i).card

theorem placeSlot {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {demand : ι → ℕ}
    (bin : ι) (fits : Fits k (Function.update demand bin (demand bin - width k))) :
    Fits (k + 1) demand := by
  obtain ⟨earlier, h⟩ := fits
  refine ⟨Fin.lastCases bin earlier, ?_⟩
  intro i
  simpa only [Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last,
    Fin.val_castSucc, Fin.val_last] using
    (show demand i ≤ (∑ j : Fin k, if earlier j = i then width j.val else 0) +
          (if bin = i then width k else 0) by
      have hi := h i
      by_cases e : i = bin
      · subst i
        rw [Function.update_self] at hi
        rw [ite_eq_left rfl]
        omega
      · rw [Function.update_of_ne e] at hi
        simpa [Ne.symm e] using hi)

theorem sum_update_sub_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (demand : ι → ℕ) (bin : ι) (w : ℕ) :
    (∑ i, Function.update demand bin (demand bin - w) i) + min (demand bin) w =
      ∑ i, demand i := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ bin),
    ← Finset.sum_erase_add _ demand (Finset.mem_univ bin), Function.update_self]
  have hcongr : (∑ i ∈ Finset.univ.erase bin, Function.update demand bin (demand bin - w) i)
      = ∑ i ∈ Finset.univ.erase bin, demand i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hcongr]
  omega

theorem activeCount_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (demand : ι → ℕ) (bin : ι) (w : ℕ) :
    activeCount (Function.update demand bin (demand bin - w)) ≤ activeCount demand := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  by_cases e : i = bin
  · subst i
    rw [Function.update_self] at hi
    omega
  · simpa [Function.update_of_ne e] using hi

theorem activeCount_sub_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (demand : ι → ℕ) (bin : ι) (w : ℕ)
    (positive : 0 < demand bin) (h : demand bin ≤ w) :
    activeCount (Function.update demand bin (demand bin - w)) < activeCount demand := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases e : i = bin
    · subst i
      rw [Function.update_self] at hi
      omega
    · simpa [Function.update_of_ne e] using hi
  · intro equality
    have member : bin ∈ Finset.univ.filter (fun i => 0 < demand i) := by simp [positive]
    rw [← equality] at member
    simp [Nat.sub_eq_zero_of_le h] at member

theorem greedyFits {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (k W : ℕ) (slotLe : ∀ j < k, width j ≤ W) (demand : ι → ℕ)
    (total : (∑ i, demand i) + (activeCount demand - 1) * (W - 1) ≤ capacity k) :
    Fits k demand := by
  induction k generalizing demand with
  | zero =>
    have hs : ∑ i, demand i = 0 := by simpa [capacity] using (show ∑ i, demand i ≤ capacity 0 by omega)
    refine ⟨Fin.elim0, fun i => ?_⟩
    have h := Finset.single_le_sum (f := demand) (fun j _ => Nat.zero_le (demand j))
      (Finset.mem_univ i)
    simp [hs] at h
    simp [h]
  | succ k ih =>
    by_cases empty : ∀ i, demand i = 0
    · exact ⟨fun _ => Classical.choice inferInstance, fun i => by simp [empty]⟩
    push Not at empty
    obtain ⟨bin, nonzero⟩ := empty
    have positive : 0 < demand bin := by omega
    let residual := Function.update demand bin (demand bin - width k)
    have split := sum_update_sub_add demand bin (width k)
    change (∑ i, residual i) + min (demand bin) (width k) = ∑ i, demand i at split
    apply placeSlot bin
    change Fits k residual
    have earlierWidths : ∀ j < k, width j ≤ W := fun j hj => slotLe j (by omega)
    by_cases zero : ∀ i, residual i = 0
    · exact ⟨fun _ => bin, fun i => by simp [zero]⟩
    apply ih earlierWidths
    rw [capacity_succ] at total
    by_cases full : width k ≤ demand bin
    · have active := activeCount_sub_le demand bin (width k)
      rw [Nat.min_eq_right full] at split
      have reserve := Nat.mul_le_mul_right (W-1)
        (Nat.sub_le_sub_right active 1)
      change activeCount residual ≤ activeCount demand at active
      change (activeCount residual - 1) * (W - 1) ≤ _ at reserve
      omega
    · have fewer := activeCount_sub_lt demand bin (width k) positive (by omega)
      push Not at zero
      obtain ⟨other, otherNonzero⟩ := zero
      have otherPositive : 0 < residual other := by omega
      have live : 0 < activeCount residual := by
        apply Finset.card_pos.mpr
        exact ⟨other, by simp [otherPositive]⟩
      change activeCount residual < activeCount demand at fewer
      have spare := Nat.mul_le_mul_right (W-1)
        (show activeCount residual ≤ activeCount demand - 1 by omega)
      have spareAdd : (activeCount residual - 1) * (W-1) + (W-1) ≤
          (activeCount demand - 1) * (W-1) := by
        rw [← Nat.succ_mul, show (activeCount residual - 1).succ = activeCount residual by omega]
        exact spare
      have slot := slotLe k (by omega)
      rw [Nat.min_eq_left (by omega)] at split
      omega

#print axioms greedyFits

end ManyPathPacking
