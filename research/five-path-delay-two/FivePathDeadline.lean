import FivePathCalendar
import FourPathDeadline

open scoped BigOperators

namespace FiveSlotPacking

open FourPathPacking

theorem calendarForFiveWalksByDeadline {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} (walk : Fin 5 → ℕ → V) (lengths : Fin 5 → ℕ)
    (steps : ∀ bin i, walk bin i = walk bin (i + 1) ∨ G.Adj (walk bin i) (walk bin (i + 1)))
    (delays : ∀ v, w v ≤ 2)
    (cover : ∀ v, ∃ bin i, i < lengths bin ∧ walk bin i = v)
    (nonempty : ∀ bin, 1 ≤ lengths bin) (lengthSum : ∑ bin, lengths bin ≤ Fintype.card V) :
    let k := ⌈Real.sqrt ((Fintype.card V : ℝ) * 2)⌉₊
    10 ≤ k → 2 * Fintype.card V + 10 ≤ k ^ 2 + k % 2 →
    ∃ S : YuWeightedBurning.Calendar V, YuWeightedBurning.Legal G w S ∧
      YuWeightedBurning.Completes G w S k := by
  let k := ⌈Real.sqrt ((Fintype.card V : ℝ) * 2)⌉₊
  change 10 ≤ k → 2 * Fintype.card V + 10 ≤ k ^ 2 + k % 2 → _
  intro hk h
  rw [← twiceCapacity k] at h
  exact legalCalendarForFiveWalks (k := k) walk lengths steps delays cover hk nonempty (by omega)

#print axioms calendarForFiveWalksByDeadline

end FiveSlotPacking
