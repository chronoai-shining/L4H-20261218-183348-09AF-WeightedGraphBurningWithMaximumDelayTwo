import ManyPathCalendar
import FourPathDeadline

open scoped BigOperators

namespace ManyPathPacking

open FourPathPacking

theorem calendarForCoveringWalksByDeadline {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} {r : ℕ} (hr : 0 < r) (walk : Fin r → ℕ → V) (lengths : Fin r → ℕ)
    (steps : ∀ bin i, walk bin i = walk bin (i + 1) ∨ G.Adj (walk bin i) (walk bin (i + 1)))
    (delays : ∀ v, w v ≤ 2)
    (cover : ∀ v, ∃ bin i, i < lengths bin ∧ walk bin i = v)
    (nonempty : ∀ bin, 1 ≤ lengths bin) (lengthSum : ∑ bin, lengths bin ≤ Fintype.card V) :
    let k := ⌈Real.sqrt ((Fintype.card V : ℝ) * 2)⌉₊
    4*r ≤ k → 2 * Fintype.card V + 2 * spare r ≤ k ^ 2 + k % 2 →
    ∃ S : YuWeightedBurning.Calendar V, YuWeightedBurning.Legal G w S ∧
      YuWeightedBurning.Completes G w S k := by
  let k := ⌈Real.sqrt ((Fintype.card V : ℝ) * 2)⌉₊
  change 4*r ≤ k → 2 * Fintype.card V + 2 * spare r ≤ k ^ 2 + k % 2 → _
  intro hk h
  rw [← twiceCapacity k] at h
  exact legalCalendarForCoveringWalks (k := k) hr walk lengths steps delays cover hk nonempty (by omega)

#print axioms calendarForCoveringWalksByDeadline

end ManyPathPacking
