import FourPathPacking

open scoped BigOperators

namespace FiveSlotPacking

open FourPathPacking

def Fits (k : ℕ) (demand : Fin 5 → ℕ) : Prop :=
  ∃ assign : Fin k → Fin 5, ∀ i, demand i ≤
    ∑ j : Fin k, if assign j = i then width j.val else 0

theorem placeLast {k : ℕ} {demand : Fin 5 → ℕ} (bin : Fin 5)
    (hbin : width k ≤ demand bin)
    (hfit : Fits k (Function.update demand bin (demand bin - width k))) :
    Fits (k + 1) demand := by
  obtain ⟨earlier, h⟩ := hfit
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

theorem placeLargest {k : ℕ} {demand : Fin 5 → ℕ}
    (positive : ∀ i, 1 ≤ demand i)
    (total : (∑ i, demand i) + 5 = capacity (k + 1))
    (enough : 5 * width k + 5 < capacity (k + 1))
    (prior : ∀ earlier : Fin 5 → ℕ, (∀ i, 1 ≤ earlier i) →
      (∑ i, earlier i) + 5 = capacity k → Fits k earlier) :
    Fits (k + 1) demand := by
  obtain ⟨bin, hbin⟩ : ∃ bin, width k < demand bin := by
    by_contra! missing
    have hsum : (∑ i, demand i) ≤ ∑ _ : Fin 5, width k :=
      Finset.sum_le_sum fun i _ => missing i
    simp at hsum
    omega
  apply placeLast bin hbin.le
  apply prior
  · intro i
    by_cases e : i = bin
    · subst i
      simp only [Function.update_self]
      omega
    · simpa [Function.update_of_ne e] using positive i
  · have ht : (∑ i, Function.update demand bin (demand bin - width k) i) + width k =
        ∑ i, demand i := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ bin),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ bin), Function.update_self]
      have hcongr : (∑ i ∈ Finset.univ.erase bin, Function.update demand bin (demand bin - width k) i)
          = ∑ i ∈ Finset.univ.erase bin, demand i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
      rw [hcongr]
      omega
    rw [capacity_succ] at total
    omega

theorem enoughFromTen {k : ℕ} (hk : 10 ≤ k) : 5 * width k + 5 < capacity (k + 1) := by
  let j := k / 2
  have hcase : k = 2 * j ∨ k = 2 * j + 1 := by dsimp [j]; omega
  have hj : 5 ≤ j := by dsimp [j]; omega
  have hsq : 0 ≤ (j - 5 : ℤ) ^ 2 := sq_nonneg _
  rcases hcase with e | e
  · rw [e, capacity_odd]
    have hwidth : width (2 * j) = 2 * j + 1 := by unfold width; omega
    rw [hwidth]
    zify
    have hj' : (5 : ℤ) ≤ j := by exact_mod_cast hj
    nlinarith
  · rw [e, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, capacity_even]
    have hwidth : width (2 * j + 1) = 2 * j + 1 := by unfold width; omega
    rw [hwidth]
    zify
    have hj' : (5 : ℤ) ≤ j := by exact_mod_cast hj
    nlinarith

end FiveSlotPacking
