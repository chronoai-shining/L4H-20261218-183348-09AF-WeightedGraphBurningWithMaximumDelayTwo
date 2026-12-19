import BurningPath

namespace YuWeightedBurning

open Finset SimpleGraph

private theorem walk_span {n : ℕ} {G : SimpleGraph (Fin n)}
    (hstep : ∀ ⦃u v : Fin n⦄, G.Adj u v → u.val ≤ v.val + 1 ∧ v.val ≤ u.val + 1)
    {u v : Fin n} (walk : G.Walk u v) :
    u.val ≤ v.val + walk.length ∧ v.val ≤ u.val + walk.length := by
  induction walk with
  | nil => simp
  | cons edge remaining ih =>
    have h := hstep edge
    rw [Walk.length_cons]
    omega

theorem path_completion_iff_capacity {n W k : ℕ} (hn : 0 < n) (hW : 0 < W)
    (G : SimpleGraph (Fin n))
    (hnext : ∀ u v : Fin n, u.val + 1 = v.val → G.Adj u v)
    (hstep : ∀ ⦃u v : Fin n⦄, G.Adj u v → u.val ≤ v.val + 1 ∧ v.val ≤ u.val + 1) :
    (∃ S : Calendar (Fin n), Legal G (fun _ => W) S ∧ Completes G (fun _ => W) S k) ↔
      n ≤ capacity W k := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [uniform_cover_iff W k]
  constructor
  · rintro ⟨centers, covered⟩
    let block (i : Fin k) := Finset.univ.filter fun v : Fin n =>
      (centers i).val ≤ v.val + radius W k i ∧ v.val ≤ (centers i).val + radius W k i
    have hcover : (Finset.univ : Finset (Fin n)) ⊆ Finset.univ.biUnion block := by
      intro v _
      obtain ⟨i, walk, htime⟩ := covered v
      have hlen : walk.length ≤ radius W k i := by
        unfold radius
        apply (Nat.le_div_iff_mul_le hW).2
        rw [Nat.mul_comm]
        omega
      obtain ⟨hleft, hright⟩ := walk_span hstep walk
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩⟩
    have hcard (i : Fin k) : (block i).card ≤ 2 * radius W k i + 1 := by
      let r := radius W k i
      let c := (centers i).val
      let start := c - r
      have contained : (block i).image Fin.val ⊆ Finset.Icc start (c + r) := by
        intro v hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        have h := (Finset.mem_filter.mp hu).2
        unfold start c r
        exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
      calc
        (block i).card = ((block i).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.Icc start (c + r)).card := Finset.card_le_card contained
        _ ≤ 2 * r + 1 := by rw [Nat.card_Icc]; dsimp [start]; omega
    calc
      n = (Finset.univ : Finset (Fin n)).card := by simp
      _ ≤ (Finset.univ.biUnion block).card := Finset.card_le_card hcover
      _ ≤ ∑ i : Fin k, (block i).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin k, (2 * radius W k i + 1) := Finset.sum_le_sum fun i _ => hcard i
      _ = capacity W k := Fin.sum_univ_eq_sum_range (fun i : ℕ => 2 * radius W k i + 1) k
  · intro henough
    obtain ⟨centers, hcenters⟩ := interval_centers W k n hn henough
    refine ⟨centers, fun v => ?_⟩
    obtain ⟨i, hleft, hright⟩ := hcenters v
    have htime := interval_radius_time W k i i.isLt
    by_cases horder : centers i ≤ v
    · obtain ⟨walk, hlen⟩ := forward_path hnext (centers i) v horder
      have hr : walk.length ≤ radius W k i := by omega
      exact ⟨i, walk, (Nat.add_le_add_left (Nat.mul_le_mul_left W hr) _).trans htime⟩
    · obtain ⟨walk, hlen⟩ := forward_path hnext v (centers i) (le_of_not_ge horder)
      have hr : walk.reverse.length ≤ radius W k i := by
        rw [Walk.length_reverse, hlen]
        omega
      exact ⟨i, walk.reverse, (Nat.add_le_add_left (Nat.mul_le_mul_left W hr) _).trans htime⟩

theorem capacity_remainder (W k : ℕ) (hW : 0 < W) :
    W * capacity W k = k*k + (k % W) * (W - k % W) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k < W
    · have hcap : capacity W k = k := by
        unfold capacity
        calc
          _ = ∑ _i ∈ range k, 1 := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [radius, Nat.div_eq_of_lt (show k-(i+1)<W by omega)]
          _ = k := by simp
      rw [hcap, Nat.mod_eq_of_lt hsmall]
      have hsplit : W = k + (W - k) := by omega
      conv_lhs => rw [hsplit]
      ring
    · let a := k-W
      have heq : a+W=k := Nat.sub_add_cancel (by omega)
      have hlt : a<k := by omega
      have hremainder : (a+W) % W = a % W := by simp
      rw [← heq, capacity_recurrence W a hW, hremainder]
      nlinarith [ih a hlt]

theorem delay_two_capacity (k : ℕ) : 2 * capacity 2 k = k*k + k % 2 := by
  rw [capacity_remainder 2 k (by decide)]
  have h := Nat.mod_lt k (by decide : 0 < 2)
  interval_cases rem : k % 2 <;> simp_all

theorem delay_two_path_completion {n k : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n))
    (hnext : ∀ u v : Fin n, u.val + 1 = v.val → G.Adj u v)
    (hstep : ∀ ⦃u v : Fin n⦄, G.Adj u v → u.val ≤ v.val + 1 ∧ v.val ≤ u.val + 1) :
    (∃ S : Calendar (Fin n), Legal G (fun _ => 2) S ∧ Completes G (fun _ => 2) S k) ↔
      2*n ≤ k*k + k % 2 := by
  rw [path_completion_iff_capacity hn (by decide : 0 < 2) G hnext hstep, ← delay_two_capacity]
  omega

end YuWeightedBurning

#print axioms YuWeightedBurning.path_completion_iff_capacity
#print axioms YuWeightedBurning.capacity_remainder
#print axioms YuWeightedBurning.delay_two_path_completion
