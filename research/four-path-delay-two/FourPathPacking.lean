import Mathlib

open scoped BigOperators

namespace FourPathPacking

def width (j : ℕ) : ℕ := 2 * (j / 2) + 1

def capacity (k : ℕ) : ℕ := ∑ j : Fin k, width j.val

def Fits (k : ℕ) (demand : Fin 4 → ℕ) : Prop :=
  ∃ assign : Fin k → Fin 4, ∀ i, demand i ≤
    ∑ j : Fin k, if assign j = i then width j.val else 0

theorem capacity_succ (k : ℕ) : capacity (k + 1) = capacity k + width k := by
  simp [capacity, Fin.sum_univ_castSucc]

theorem placeLast {k : ℕ} {demand : Fin 4 → ℕ} (bin : Fin 4)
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

theorem placeLargest {k : ℕ} {demand : Fin 4 → ℕ}
    (positive : ∀ i, 1 ≤ demand i)
    (total : (∑ i, demand i) + 2 = capacity (k + 1))
    (enough : 4 * width k + 2 < capacity (k + 1))
    (prior : ∀ earlier : Fin 4 → ℕ, (∀ i, 1 ≤ earlier i) →
      (∑ i, earlier i) + 2 = capacity k → Fits k earlier) :
    Fits (k + 1) demand := by
  obtain ⟨bin, hbin⟩ : ∃ bin, width k < demand bin := by
    by_contra! missing
    have hsum : (∑ i, demand i) ≤ ∑ _ : Fin 4, width k :=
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

theorem capacity_even (j : ℕ) : capacity (2 * j) = 2 * j ^ 2 := by
  induction j with
  | zero => simp [capacity]
  | succ j ih =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, capacity_succ, capacity_succ, ih]
    have w₁ : width (2 * j) = 2 * j + 1 := by unfold width; omega
    have w₂ : width (2 * j + 1) = 2 * j + 1 := by unfold width; omega
    rw [w₁, w₂]
    ring

theorem capacity_odd (j : ℕ) : capacity (2 * j + 1) = 2 * j ^ 2 + 2 * j + 1 := by
  rw [capacity_succ, capacity_even]
  unfold width
  omega

theorem enoughFromEight {k : ℕ} (hk : 8 ≤ k) : 4 * width k + 2 < capacity (k + 1) := by
  let j := k / 2
  have hcase : k = 2 * j ∨ k = 2 * j + 1 := by dsimp [j]; omega
  have hj : 4 ≤ j := by dsimp [j]; omega
  have hsq : 0 ≤ (j - 4 : ℤ) ^ 2 := sq_nonneg _
  rcases hcase with e | e
  · rw [e, capacity_odd]
    have hwidth : width (2 * j) = 2 * j + 1 := by unfold width; omega
    rw [hwidth]
    zify
    have hj' : (4 : ℤ) ≤ j := by exact_mod_cast hj
    nlinarith
  · rw [e, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, capacity_even]
    have hwidth : width (2 * j + 1) = 2 * j + 1 := by unfold width; omega
    rw [hwidth]
    zify
    have hj' : (4 : ℤ) ≤ j := by exact_mod_cast hj
    nlinarith

end FourPathPacking
