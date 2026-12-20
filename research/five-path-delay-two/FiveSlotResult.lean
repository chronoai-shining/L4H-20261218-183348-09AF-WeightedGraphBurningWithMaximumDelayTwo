import FiveBaseRows1
import FiveBaseRows2
import FiveBaseRows3
import FiveBaseRows4
import FiveBaseRows5
import FiveBaseRows6
import FiveBaseRows7
import FiveBaseRows8
import FiveBaseRows9
import Mathlib.Data.Fin.Tuple.Sort

open scoped BigOperators

namespace FiveSlotPacking

open FourPathPacking

private theorem checkedRow (a b : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (htotal : a + 4*b ≤ 45) : ∃ words, VerifyRow a b words := by
  have haMax : a ≤ 9 := by omega
  interval_cases a
  · have hbMax : b ≤ 11 := by omega
    interval_cases b
    · exact base_1_1
    · exact base_1_2
    · exact base_1_3
    · exact base_1_4
    · exact base_1_5
    · exact base_1_6
    · exact base_1_7
    · exact base_1_8
    · exact base_1_9
    · exact base_1_10
    · exact base_1_11
  · have hbMax : b ≤ 10 := by omega
    interval_cases b
    · exact base_2_2
    · exact base_2_3
    · exact base_2_4
    · exact base_2_5
    · exact base_2_6
    · exact base_2_7
    · exact base_2_8
    · exact base_2_9
    · exact base_2_10
  · have hbMax : b ≤ 10 := by omega
    interval_cases b
    · exact base_3_3
    · exact base_3_4
    · exact base_3_5
    · exact base_3_6
    · exact base_3_7
    · exact base_3_8
    · exact base_3_9
    · exact base_3_10
  · have hbMax : b ≤ 10 := by omega
    interval_cases b
    · exact base_4_4
    · exact base_4_5
    · exact base_4_6
    · exact base_4_7
    · exact base_4_8
    · exact base_4_9
    · exact base_4_10
  · have hbMax : b ≤ 10 := by omega
    interval_cases b
    · exact base_5_5
    · exact base_5_6
    · exact base_5_7
    · exact base_5_8
    · exact base_5_9
    · exact base_5_10
  · have hbMax : b ≤ 9 := by omega
    interval_cases b
    · exact base_6_6
    · exact base_6_7
    · exact base_6_8
    · exact base_6_9
  · have hbMax : b ≤ 9 := by omega
    interval_cases b
    · exact base_7_7
    · exact base_7_8
    · exact base_7_9
  · have hbMax : b ≤ 9 := by omega
    interval_cases b
    · exact base_8_8
    · exact base_8_9
  · have hbMax : b ≤ 9 := by omega
    interval_cases b
    · exact base_9_9

private theorem fitsTenSorted (demand : Fin 5 → ℕ) (positive : ∀ i, 1 ≤ demand i)
    (sorted : Monotone demand) (total : (∑ i, demand i) + 5 = capacity 10) :
    Fits 10 demand := by
  have hs : demand 0 + demand 1 + demand 2 + demand 3 + demand 4 = 45 := by
    have hc : capacity 10 = 50 := by decide
    rw [hc] at total
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at total
    change demand 0 + (demand 1 + (demand 2 + (demand 3 + demand 4))) + 5 = 50 at total
    omega
  have hab : demand 0 ≤ demand 1 := sorted (by decide)
  have hbc : demand 1 ≤ demand 2 := sorted (by decide)
  have hcd : demand 2 ≤ demand 3 := sorted (by decide)
  have hde : demand 3 ≤ demand 4 := sorted (by decide)
  obtain ⟨words, hw⟩ := checkedRow (demand 0) (demand 1) (positive _) hab (by omega)
  have hfit := witnessOfRow hw (c := demand 2) (d := demand 3)
    (positive _) hab hbc hcd (by omega)
  have eq : baseDemand (demand 0) (demand 1) (demand 2) (demand 3) = demand := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · change 45 - demand 0 - demand 1 - demand 2 - demand 3 = demand 4
      omega
  exact eq ▸ hfit

private theorem fitsTen (demand : Fin 5 → ℕ) (positive : ∀ i, 1 ≤ demand i)
    (total : (∑ i, demand i) + 5 = capacity 10) : Fits 10 demand := by
  let perm := Tuple.sort demand
  obtain ⟨assign, covered⟩ := fitsTenSorted (demand ∘ perm)
    (fun i => positive (perm i)) (Tuple.monotone_sort demand) (by
      simpa only [Function.comp_apply, Equiv.sum_comp] using total)
  refine ⟨perm ∘ assign, ?_⟩
  intro i
  have bound := covered (perm.symm i)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at bound ⊢
  simpa only [Equiv.eq_symm_apply] using bound

theorem fitAtSlackFive (k : ℕ) (hk : 10 ≤ k) (demand : Fin 5 → ℕ)
    (positive : ∀ i, 1 ≤ demand i)
    (total : (∑ i, demand i) + 5 = capacity k) : Fits k demand := by
  revert demand
  induction k, hk using Nat.le_induction with
  | base => exact fitsTen
  | succ k hk ih =>
    intro demand positive total
    exact placeLargest positive total (enoughFromTen hk) ih

theorem fitWithSlackFive (k : ℕ) (hk : 10 ≤ k) (demand : Fin 5 → ℕ)
    (positive : ∀ i, 1 ≤ demand i)
    (total : (∑ i, demand i) + 5 ≤ capacity k) : Fits k demand := by
  let spare := capacity k - ((∑ i, demand i) + 5)
  let padded := Function.update demand 0 (demand 0 + spare)
  have hpoint (i : Fin 5) : demand i ≤ padded i := by
    by_cases hi : i = 0
    · subst i
      simp [padded]
    · simp [padded, Function.update_of_ne hi]
  have hsum : (∑ i, padded i) = (∑ i, demand i) + spare := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin 5)),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin 5))]
    have hl : (∑ i ∈ Finset.univ.erase 0, padded i) = ∑ i ∈ Finset.univ.erase 0, demand i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [padded, Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [hl]
    simp [padded, add_assoc]
  obtain ⟨assign, has⟩ := fitAtSlackFive k hk padded
    (fun i => (positive i).trans (hpoint i)) (by rw [hsum]; dsimp [spare]; omega)
  exact ⟨assign, fun i => (hpoint i).trans (has i)⟩

#print axioms fitWithSlackFive

end FiveSlotPacking
