import Target
import Mathlib

namespace YuWeightedBurning

variable {V : Type*} {G H : SimpleGraph V} {w u : V → ℕ}

theorem active_mono_time {S : Calendar V} {r q : ℕ} {v : V}
    (h : ActiveBy G w S r v) (hr : r≤q) : ActiveBy G w S q v := by
  cases h with
  | source h ht => exact .source h (ht.trans hr)
  | transmit h e ht => exact .transmit h e (ht.trans hr)

theorem active_time_local {S T : Calendar V} {r : ℕ} {v : V}
    (hs : ∀ i<r, S i=T i) (h : ActiveBy G w S r v) : ActiveBy G w T r v := by
  induction h with
  | @source t r v h ht =>
    exact .source ((hs t (by omega)).symm ▸ h) ht
  | transmit h e ht ih =>
    apply ActiveBy.transmit (ih (fun i hi => hs i (by omega))) e ht

theorem active_mono_graph_delay {S : Calendar V} {r : ℕ} {v : V}
    (hG : G≤H) (hw : u≤w)
    (h : ActiveBy G w S r v) : ActiveBy H u S r v := by
  induction h with
  | source h ht => exact .source h ht
  | transmit h e ht ih =>
    exact .transmit ih (hG e) (le_trans (Nat.add_le_add_left (hw _) _) ht)

open Classical in
noncomputable def legalize (G : SimpleGraph V) (w : V → ℕ) (S : Calendar V) (t : ℕ) :
    Option V :=
  match S t with
  | none => none
  | some v =>
    if ActiveBy G w (fun i => if _h : i<t then legalize G w S i else none) t v
    then none else some v
termination_by t

theorem legalize_active_iff (S : Calendar V) (t : ℕ) (v : V) :
    ActiveBy G w (fun i => if i<t then legalize G w S i else none) t v ↔
    ActiveBy G w (legalize G w S) t v := by
  constructor <;> intro h
  · exact active_time_local (fun i hi => by simp [hi]) h
  · exact active_time_local (fun i hi => by simp [hi]) h

theorem legalize_legal (S : Calendar V) : Legal G w (legalize G w S) := by
  intro t v hv
  rw [legalize] at hv
  split at hv
  · simp at hv
  · rename_i u hu
    split at hv
    · simp at hv
    · cases hv
      exact fun h => ‹¬ _› ((legalize_active_iff S t v).mpr h)

theorem legalize_reaches_source {S : Calendar V} {t : ℕ} {v : V}
    (h : S t=some v) : ActiveBy G w (legalize G w S) (t+1) v := by
  classical
  by_cases ha : ActiveBy G w (legalize G w S) t v
  · exact active_mono_time ha (Nat.le_succ t)
  · apply ActiveBy.source _ (le_rfl)
    have hnot := fun hv => ha ((legalize_active_iff S t v).mp hv)
    rw [legalize,h]
    change (if _ then none else some v) = some v
    exact ite_eq_right hnot

theorem legalize_preserves {S : Calendar V} {r : ℕ} {v : V}
    (h : ActiveBy G w S r v) : ActiveBy G w (legalize G w S) r v := by
  induction h with
  | source h ht => exact active_mono_time (legalize_reaches_source h) ht
  | transmit h e ht ih => exact .transmit ih e ht

theorem active_walk {S : Calendar V} {W r : ℕ} {v : V}
    (h : ActiveBy G (fun _ => W) S r v) :
    ∃ (t : ℕ) (s : V) (p : G.Walk s v), S t=some s ∧ t+1+W*p.length≤r := by
  induction h with
  | source h ht =>
    exact ⟨_,_,.nil,h,by simpa using ht⟩
  | transmit h e ht ih =>
    obtain ⟨t,s,p,hs,hp⟩ := ih
    refine ⟨t,s,p.concat e,hs,?_⟩
    simp [SimpleGraph.Walk.length_concat,Nat.mul_add]
    omega

theorem reach_by_walk {S : Calendar V} {W t : ℕ} {s v : V}
    (hs : S t=some s) (p : G.Walk s v) :
    ActiveBy G (fun _ => W) S (t+1+W*p.length) v := by
  induction p using SimpleGraph.Walk.concatRec with
  | Hnil => exact .source hs (by simp)
  | Hconcat p e ih =>
    exact .transmit (ih hs) e (by simp [SimpleGraph.Walk.length_concat,Nat.mul_add,Nat.add_assoc])

theorem uniform_cover_iff [Nonempty V] (W k : ℕ) :
    (∃ S : Calendar V, Legal G (fun _ => W) S ∧ Completes G (fun _ => W) S k) ↔
    (∃ center : ℕ → V, ∀ v, ∃ i : Fin k, ∃ p : G.Walk (center i) v,
      i.val+1+W*p.length≤k) := by
  classical
  constructor
  · rintro ⟨S,_,h⟩
    refine ⟨fun i => (S i).getD (Classical.choice inferInstance),?_⟩
    intro v
    obtain ⟨i,s,p,hs,ht⟩ := active_walk (h v)
    let j : Fin k := ⟨i,by omega⟩
    have heq : (S j).getD (Classical.choice inferInstance) = s := by simp [j,hs]
    refine ⟨j,p.copy heq.symm rfl,?_⟩
    simpa [j,SimpleGraph.Walk.length_copy] using ht
  · rintro ⟨center,h⟩
    let S : Calendar V := fun i => some (center i)
    refine ⟨legalize G (fun _=>W) S,legalize_legal S,?_⟩
    intro v
    obtain ⟨i,p,hp⟩ := h v
    exact legalize_preserves (active_mono_time (reach_by_walk (S:=S) rfl p) hp)

theorem reduce_uniform {W k : ℕ} (hG : G≤H) (hw : ∀ v, w v≤W)
    (h : ∃ S : Calendar V, Completes G (fun _ => W) S k) :
    ∃ S : Calendar V, Legal H w S ∧ Completes H w S k := by
  obtain ⟨S,hS⟩ := h
  exact ⟨_,legalize_legal S,fun v => legalize_preserves (active_mono_graph_delay hG hw (hS v))⟩

def UniformTreeBound (W : ℕ) (n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V], Fintype.card V ≤ n →
    ∀ T : SimpleGraph V, T.IsTree →
      ∃ S : Calendar V, Completes T (fun _ => W) S
        (Nat.ceil (Real.sqrt ((Fintype.card V : ℝ) * (W : ℝ))))

theorem tree_reduction {W n : ℕ} (h : UniformTreeBound W n)
    {V : Type} [Fintype V] (hn : Fintype.card V≤n)
    (G : SimpleGraph V) (hc : G.Connected) (w : V → ℕ)
    (hw : maximumDelay w = W) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S
      (Nat.ceil (Real.sqrt ((Fintype.card V : ℝ) * (maximumDelay w : ℝ)))) := by
  obtain ⟨T,hle,ht⟩ := hc.exists_isTree_le
  rw [hw]
  apply reduce_uniform hle (fun v => ?_) (h V hn T ht)
  rw [← hw]
  exact Finset.le_sup (f:=w) (Finset.mem_univ v)

end YuWeightedBurning

#print axioms YuWeightedBurning.uniform_cover_iff
#print axioms YuWeightedBurning.tree_reduction
