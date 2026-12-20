import FourPathPacking

open scoped BigOperators

namespace FourPathPacking

def decodedAssignment (packed : ℕ) (j : Fin 8) : Fin 4 :=
  ⟨(packed >>> (2 * j.val)) % 4, Nat.mod_lt _ (by decide)⟩

def baseDemand (a b c : ℕ) : Fin 4 → ℕ := ![a, b, c, 30 - a - b - c]

def rowAssignment (words b c : ℕ) : ℕ :=
  (words >>> (16 * (b * 31 + c))) % 65536

def VerifyRow (a words : ℕ) : Prop :=
  ∀ b c : Fin 31, 1 ≤ b.val → 1 ≤ c.val → a + b.val + c.val < 30 →
    ∀ i, baseDemand a b.val c.val i ≤
      ∑ j : Fin 8, if decodedAssignment (rowAssignment words b.val c.val) j = i
        then width j.val else 0

instance (a words : ℕ) : Decidable (VerifyRow a words) := by
  unfold VerifyRow
  infer_instance

theorem witnessOfRow {a words : ℕ} (h : VerifyRow a words) {b c : ℕ}
    (hb : 0 < b) (hc : 0 < c) (htotal : a + b + c < 30) :
    Fits 8 (baseDemand a b c) := by
  exact ⟨decodedAssignment (rowAssignment words b c),
    h ⟨b, by omega⟩ ⟨c, by omega⟩ hb hc htotal⟩

end FourPathPacking
