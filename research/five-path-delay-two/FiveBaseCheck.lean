import FiveSlotPacking

open scoped BigOperators

namespace FiveSlotPacking

open FourPathPacking

def decodedAssignment (packed : ℕ) (j : Fin 10) : Fin 5 :=
  ⟨((packed >>> (3 * j.val)) % 8) % 5, Nat.mod_lt _ (by decide)⟩

def baseDemand (a b c d : ℕ) : Fin 5 → ℕ := ![a, b, c, d, 45 - a - b - c - d]

def rowAssignment (words c d : ℕ) : ℕ :=
  (words >>> (30 * (c * 23 + d))) % (2^30)

def VerifyRow (a b words : ℕ) : Prop :=
  ∀ c : Fin 16, ∀ d : Fin 23,
    b ≤ c.val → c.val ≤ d.val → a + b + c.val + 2 * d.val ≤ 45 →
      ∀ i, baseDemand a b c.val d.val i ≤
        ∑ j : Fin 10, if decodedAssignment (rowAssignment words c.val d.val) j = i
          then width j.val else 0

instance (a b words : ℕ) : Decidable (VerifyRow a b words) := by
  unfold VerifyRow
  infer_instance

theorem witnessOfRow {a b words c d : ℕ} (h : VerifyRow a b words)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (htotal : a + b + c + 2*d ≤ 45) :
    Fits 10 (baseDemand a b c d) := by
  exact ⟨decodedAssignment (rowAssignment words c d),
    h ⟨c, by omega⟩ ⟨d, by omega⟩ hbc hcd htotal⟩

end FiveSlotPacking
