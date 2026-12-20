import FourPathCalendar

open scoped BigOperators

namespace FourPathPacking

theorem twiceCapacity (k : ℕ) : 2 * capacity k = k ^ 2 + k % 2 := by
  rcases (show k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 by omega) with h | h
  · nth_rw 1 [h]
    rw [capacity_even]
    have hparity : k % 2 = 0 := by omega
    rw [hparity]
    nlinarith
  · nth_rw 1 [h]
    rw [capacity_odd]
    have hparity : k % 2 = 1 := by omega
    rw [hparity]
    nlinarith

theorem calendarForFourWalksByDeadline {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} (walk : Fin 4 → ℕ → V) (lengths : Fin 4 → ℕ)
    (steps : ∀ bin i, walk bin i = walk bin (i + 1) ∨ G.Adj (walk bin i) (walk bin (i + 1)))
    (delays : ∀ v, w v ≤ 2)
    (cover : ∀ v, ∃ bin i, i < lengths bin ∧ walk bin i = v)
    (nonempty : ∀ bin, 1 ≤ lengths bin) (lengthSum : ∑ bin, lengths bin ≤ Fintype.card V) :
    let k := ⌈Real.sqrt ((Fintype.card V : ℝ) * 2)⌉₊
    8 ≤ k → 2 * Fintype.card V + 4 ≤ k ^ 2 + k % 2 →
    ∃ S : YuWeightedBurning.Calendar V, YuWeightedBurning.Legal G w S ∧
      YuWeightedBurning.Completes G w S k := by
  let k := ⌈Real.sqrt ((Fintype.card V : ℝ) * 2)⌉₊
  change 8 ≤ k → 2 * Fintype.card V + 4 ≤ k ^ 2 + k % 2 → _
  intro hk h
  rw [← twiceCapacity k] at h
  exact legalCalendarForFourWalks (k := k) walk lengths steps delays cover hk nonempty (by omega)

#print axioms calendarForFourWalksByDeadline

end FourPathPacking
