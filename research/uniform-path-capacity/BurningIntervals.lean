import BurningReduction

namespace YuWeightedBurning

open scoped BigOperators
open Finset

def radius (W k i : ℕ) : ℕ := (k-(i+1))/W
def capacity (W k : ℕ) : ℕ := ∑ i ∈ range k, (2*radius W k i+1)

theorem capacity_recurrence (W k : ℕ) (hW : 0<W) :
    capacity W (k+W) = capacity W k + 2*k + W := by
  rw [capacity,Finset.sum_range_add]
  have hfirst : ∑ i ∈ range k, (2*radius W (k+W) i+1) =
      ∑ i ∈ range k, ((2*radius W k i+1)+2) := by
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    have heq : k+W-(i+1) = (k-(i+1))+W := by omega
    unfold radius
    rw [heq,Nat.add_div_right _ hW]
    omega
  have hlast : ∑ i ∈ range W, (2*radius W (k+W) (k+i)+1) = W := by
    calc
      _ = ∑ _i ∈ range W, 1 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hW' : k+W-(k+i+1)<W := by omega
        simp [radius,Nat.div_eq_of_lt hW']
      _ = W := by simp
  rw [hfirst,hlast,Finset.sum_add_distrib]
  simp [capacity,Nat.mul_comm]

theorem capacity_bound (W k : ℕ) (hW : 0<W) :
    k*k ≤ W*capacity W k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k<W
    · have heq : capacity W k = k := by
        unfold capacity
        calc
          _ = ∑ _i ∈ range k, 1 := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [radius,Nat.div_eq_of_lt (show k-(i+1)<W by omega)]
          _ = k := by simp
      rw [heq]
      exact Nat.mul_le_mul_right _ h.le
    · let a := k-W
      have ha : a+W=k := Nat.sub_add_cancel (by omega)
      have ha' : a<k := by omega
      have hh := ih a ha'
      rw [← ha,capacity_recurrence W a hW]
      nlinarith

end YuWeightedBurning

#print axioms YuWeightedBurning.capacity_bound
