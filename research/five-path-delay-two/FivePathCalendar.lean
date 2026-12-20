import FiveSlotResult
import WalkCalendar

open scoped BigOperators

namespace FiveSlotPacking

open FourPathPacking

private def HasCenters (k : ℕ) (lengths : Fin 5 → ℕ) : Prop :=
  ∃ center : ℕ → Fin 5 × ℕ, ∀ bin i, i < lengths bin →
    ∃ j < k, (center j).1 = bin ∧ i ≤ (center j).2 + j / 2 ∧ (center j).2 ≤ i + j / 2

private theorem assignCenters (k : ℕ) (assign : Fin k → Fin 5) :
    HasCenters k (fun bin => ∑ j : Fin k, if assign j = bin then width j.val else 0) := by
  induction k with
  | zero =>
    refine ⟨fun _ => (0, 0), fun bin i hi => ?_⟩
    simp at hi
  | succ k ih =>
    let oldCapacity (bin : Fin 5) := ∑ j : Fin k, if assign j.castSucc = bin then width j.val else 0
    let newBin := assign (Fin.last k)
    obtain ⟨previous, covers⟩ := ih (fun j => assign j.castSucc)
    let center (j : ℕ) := if j = k then (newBin, oldCapacity newBin + k / 2) else previous j
    refine ⟨center, fun bin i hi => ?_⟩
    have hcapacity : (∑ j : Fin (k + 1), if assign j = bin then width j.val else 0) =
        oldCapacity bin + (if newBin = bin then width k else 0) := by
      simp [oldCapacity, newBin, Fin.sum_univ_castSucc]
    change i < ∑ j : Fin (k + 1), if assign j = bin then width j.val else 0 at hi
    rw [hcapacity] at hi
    by_cases hprior : i < oldCapacity bin
    · obtain ⟨j, hj, hbin, hlo, hhi⟩ := covers bin i hprior
      exact ⟨j, by omega, by simpa [center, Nat.ne_of_lt hj] using ⟨hbin, hlo, hhi⟩⟩
    · have heq : newBin = bin := by
        by_contra h
        simp [h] at hi
        exact hprior hi
      subst bin
      simp only [ite_true] at hi
      unfold width at hi
      refine ⟨k, by omega, ?_⟩
      simp only [center, ite_true, true_and]
      omega

theorem legalCalendarForFiveWalks {V : Type*} {G : SimpleGraph V} {w : V → ℕ} {k : ℕ}
    (walk : Fin 5 → ℕ → V) (lengths : Fin 5 → ℕ)
    (steps : ∀ bin i, walk bin i = walk bin (i + 1) ∨ G.Adj (walk bin i) (walk bin (i + 1)))
    (delays : ∀ v, w v ≤ 2)
    (cover : ∀ v, ∃ bin i, i < lengths bin ∧ walk bin i = v)
    (hk : 10 ≤ k) (nonempty : ∀ bin, 1 ≤ lengths bin)
    (fits : (∑ bin, lengths bin) + 5 ≤ capacity k) :
    ∃ S : YuWeightedBurning.Calendar V, YuWeightedBurning.Legal G w S ∧
      YuWeightedBurning.Completes G w S k := by
  obtain ⟨assign, enough⟩ := fitWithSlackFive k hk lengths nonempty fits
  obtain ⟨center, covered⟩ := assignCenters k assign
  let S : YuWeightedBurning.Calendar V := fun t =>
    let point := center (k - 1 - t)
    if t < k then some (walk point.1 point.2) else none
  apply (YuWeightedBurning.completes_iff_legal_completes G w k).mp
  refine ⟨S, fun v => ?_⟩
  obtain ⟨bin, i, hi, rfl⟩ := cover v
  obtain ⟨j, hj, sameBin, lower, upper⟩ := covered bin i (hi.trans_le (enough bin))
  refine YuWeightedBurning.reach_of_center (steps bin) delays hj ?_ lower upper
  have flip : k - 1 - (k - 1 - j) = j := by omega
  have inTime : k - 1 - j < k := by omega
  simp [S, flip, inTime, sameBin]

#print axioms legalCalendarForFiveWalks

end FiveSlotPacking
