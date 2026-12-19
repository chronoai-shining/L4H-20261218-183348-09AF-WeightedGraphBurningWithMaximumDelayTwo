import BurningIntervals

namespace YuWeightedBurning

open Finset

theorem interval_exists (f : ℕ → ℕ) (k v : ℕ)
    (hv : v < ∑ i ∈ range k, f i) :
    ∃ i<k, (∑ j ∈ range i, f j) ≤ v ∧ v < (∑ j ∈ range i, f j)+f i := by
  induction k with
  | zero => simp at hv
  | succ k ih =>
    rw [Finset.sum_range_succ] at hv
    by_cases h : v < ∑ i ∈ range k, f i
    · obtain ⟨i,hi,hl,hr⟩ := ih h
      exact ⟨i,by omega,hl,hr⟩
    · exact ⟨k,by omega,by omega,hv⟩

theorem interval_centers (W k n : ℕ) (hn : 0<n) (hN : n≤capacity W k) :
    ∃ center : ℕ → Fin n, ∀ v : Fin n, ∃ i : Fin k,
      (center i).val ≤ v.val + radius W k i ∧ v.val ≤ (center i).val + radius W k i := by
  let f (i : ℕ) := 2*radius W k i+1
  let start (i : ℕ) := ∑ j ∈ range i, f j
  let center : ℕ → Fin n := fun i => ⟨min (start i+radius W k i) (n-1),by omega⟩
  refine ⟨center,?_⟩
  intro v
  have hv : v.val<∑ i ∈ range k, f i := v.isLt.trans_le hN
  obtain ⟨i,hi,hl,hr⟩ := interval_exists f k v hv
  refine ⟨⟨i,hi⟩,?_⟩
  change min (start i + radius W k i) (n-1) ≤ v.val+radius W k i ∧
      v.val ≤ min (start i+radius W k i) (n-1)+radius W k i
  change start i≤v.val at hl
  change v.val<start i+(2*radius W k i+1) at hr
  have hvn := v.isLt
  omega

theorem interval_radius_time (W k i : ℕ) (hi : i<k) :
    i+1+W*radius W k i ≤ k := by
  have h := Nat.div_mul_le_self (k-(i+1)) W
  unfold radius
  rw [Nat.mul_comm W]
  omega

theorem timeline_witness (W n : ℕ) (hW : 0<W) :
    n≤capacity W (Nat.ceil (Real.sqrt ((n:ℝ)*W))) := by
  let k := Nat.ceil (Real.sqrt ((n:ℝ)*W))
  have hs : Real.sqrt ((n:ℝ)*W) ≤ (k:ℝ) := Nat.le_ceil _
  have hsq := Real.sq_sqrt (by positivity : 0≤(n:ℝ)*W)
  have hm : (n:ℝ)*W ≤ (k:ℝ)*(k:ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ (k:ℝ)+Real.sqrt ((n:ℝ)*W) by positivity)]
  have hm' : n*W≤k*k := by exact_mod_cast hm
  have hc := capacity_bound W k hW
  rw [Nat.mul_comm W] at hc
  exact Nat.le_of_mul_le_mul_right (hm'.trans hc) hW

theorem forward_path {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : ∀ a b : Fin n, a.val+1=b.val → G.Adj a b)
    (a b : Fin n) (hab : a≤b) :
    ∃ p : G.Walk a b, p.length = b.val-a.val := by
  by_cases he : a=b
  · subst b
    exact ⟨.nil,by simp⟩
  · let a' : Fin n := ⟨a.val+1,by have := b.isLt; simp only [Fin.le_def] at hab; omega⟩
    have hah : a<a' := by simp [a',Fin.lt_def]
    have hle : a'≤b := by
      simp only [Fin.le_def] at hab ⊢
      have hne : a.val≠b.val := fun h => he (Fin.ext h)
      dsimp [a']
      omega
    obtain ⟨p,hp⟩ := forward_path hG a' b hle
    refine ⟨.cons (hG a a' rfl) p,?_⟩
    rw [SimpleGraph.Walk.length_cons,hp]
    change b.val-(a.val+1)+1=b.val-a.val
    simp only [Fin.le_def] at hle
    dsimp [a'] at hle
    omega
termination_by b.val-a.val
decreasing_by
  simp only [Fin.le_def] at hle
  dsimp [a'] at hle ⊢
  omega

theorem path_burning {n : ℕ} (hn : 0<n) (W : ℕ) (hW : 0<W)
    (G : SimpleGraph (Fin n))
    (hG : ∀ a b : Fin n, a.val+1=b.val → G.Adj a b) :
    ∃ S : Calendar (Fin n), Legal G (fun _=>W) S ∧ Completes G (fun _=>W) S
      (Nat.ceil (Real.sqrt ((n:ℝ)*W))) := by
  let k := Nat.ceil (Real.sqrt ((n:ℝ)*W))
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  apply (uniform_cover_iff (G:=G) W k).2
  obtain ⟨center,hc⟩ := interval_centers W k n hn (timeline_witness W n hW)
  refine ⟨center,?_⟩
  intro v
  obtain ⟨i,ha,hb⟩ := hc v
  have htime := interval_radius_time W k i i.isLt
  by_cases h : center i≤v
  · obtain ⟨p,hp⟩ := forward_path hG (center i) v h
    have hlen : p.length≤radius W k i := by omega
    exact ⟨i,p,(Nat.add_le_add_left (Nat.mul_le_mul_left W hlen) _).trans htime⟩
  · obtain ⟨p,hp⟩ := forward_path hG v (center i) (le_of_not_ge h)
    have hlen : p.reverse.length≤radius W k i := by simpa [hp,Nat.sub_le_iff_le_add,Nat.add_comm] using ha
    exact ⟨i,p.reverse,(Nat.add_le_add_left (Nat.mul_le_mul_left W hlen) _).trans htime⟩

end YuWeightedBurning

#print axioms YuWeightedBurning.path_burning
