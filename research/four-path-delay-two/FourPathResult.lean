import BaseRows0
import BaseRows1
import BaseRows2
import BaseRows3
import BaseRows4
import BaseRows5
import BaseRows6

open scoped BigOperators

namespace FourPathPacking

private theorem checkedRow (a : ℕ) (hlo : 1 ≤ a) (hhi : a ≤ 27) :
    ∃ words, VerifyRow a words := by
  interval_cases a
  · exact baseRow1
  · exact baseRow2
  · exact baseRow3
  · exact baseRow4
  · exact baseRow5
  · exact baseRow6
  · exact baseRow7
  · exact baseRow8
  · exact baseRow9
  · exact baseRow10
  · exact baseRow11
  · exact baseRow12
  · exact baseRow13
  · exact baseRow14
  · exact baseRow15
  · exact baseRow16
  · exact baseRow17
  · exact baseRow18
  · exact baseRow19
  · exact baseRow20
  · exact baseRow21
  · exact baseRow22
  · exact baseRow23
  · exact baseRow24
  · exact baseRow25
  · exact baseRow26
  · exact baseRow27

private theorem fitsEight (demand : Fin 4 → ℕ) (positive : ∀ i, 1 ≤ demand i)
    (total : (∑ i, demand i) + 2 = capacity 8) : Fits 8 demand := by
  have hs : demand 0 + demand 1 + demand 2 + demand 3 = 30 := by
    have hc : capacity 8 = 32 := by decide
    rw [hc] at total
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at total
    change demand 0 + (demand 1 + (demand 2 + demand 3)) + 2 = 32 at total
    omega
  obtain ⟨words, hw⟩ := checkedRow (demand 0) (positive _) (by
    have h1 := positive 1
    have h2 := positive 2
    have h3 := positive 3
    omega)
  have hfit := witnessOfRow hw (b := demand 1) (c := demand 2)
    (positive _) (positive _) (by have h3 := positive 3; omega)
  have eq : baseDemand (demand 0) (demand 1) (demand 2) = demand := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change 30 - demand 0 - demand 1 - demand 2 = demand 3
      omega
  exact eq ▸ hfit

theorem fitAtSlackTwo (k : ℕ) (hk : 8 ≤ k) (demand : Fin 4 → ℕ)
    (positive : ∀ i, 1 ≤ demand i)
    (total : (∑ i, demand i) + 2 = capacity k) : Fits k demand := by
  revert demand
  induction k, hk using Nat.le_induction with
  | base => exact fitsEight
  | succ k hk ih =>
    intro demand positive total
    exact placeLargest positive total (enoughFromEight hk) ih

theorem fitWithSlackTwo (k : ℕ) (hk : 8 ≤ k) (demand : Fin 4 → ℕ)
    (positive : ∀ i, 1 ≤ demand i)
    (total : (∑ i, demand i) + 2 ≤ capacity k) : Fits k demand := by
  let spare := capacity k - ((∑ i, demand i) + 2)
  let padded := Function.update demand 0 (demand 0 + spare)
  have hpoint (i : Fin 4) : demand i ≤ padded i := by
    by_cases hi : i = 0
    · subst i
      simp [padded]
    · simp [padded, Function.update_of_ne hi]
  have hsum : (∑ i, padded i) = (∑ i, demand i) + spare := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin 4)),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin 4))]
    have hl : (∑ i ∈ Finset.univ.erase 0, padded i) = ∑ i ∈ Finset.univ.erase 0, demand i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [padded, Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [hl]
    simp [padded, add_assoc]
  obtain ⟨assign, has⟩ := fitAtSlackTwo k hk padded
    (fun i => (positive i).trans (hpoint i)) (by rw [hsum]; dsimp [spare]; omega)
  exact ⟨assign, fun i => (hpoint i).trans (has i)⟩

#print axioms fitWithSlackTwo

end FourPathPacking
