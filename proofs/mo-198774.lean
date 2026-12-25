import OMAStatements.S_mo_198774
import Mathlib

namespace OMA.P_mo_198774

open OMA.S_mo_198774

/-- the rotation `x ↦ x + 1` of `ZMod 3` -/
def rot : Equiv.Perm (ZMod 3) := Equiv.addRight 1

/-- the reflection `x ↦ -x` of `ZMod 3` -/
def refl : Equiv.Perm (ZMod 3) := Equiv.neg (ZMod 3)

lemma rot_pow_cube : ∀ k : ZMod 3, (rot ^ k.val) ^ 3 = 1 := by decide

lemma conj_diff : ∀ a b : ZMod 3, a ≠ b →
    ∃ g : Equiv.Perm (ZMod 3), g * (rot ^ a.val * (rot ^ b.val)⁻¹) * g⁻¹ = rot := by
  decide

lemma eq_of_cube : ∀ p q : Equiv.Perm (ZMod 3), p ^ 3 = 1 → q ^ 3 = 1 → p 0 = q 0 → p = q := by
  decide

end OMA.P_mo_198774

open OMA.P_mo_198774 OMA.S_mo_198774 in
theorem OMA.solution : type_of% @OMA.S_mo_198774.main := by
  intro V G
  constructor
  · rintro ⟨col, hcol⟩
    refine ⟨rot, fun v => rot ^ (col v).val, by decide, by decide, fun v => rot_pow_cube _, ?_⟩
    intro u v huv
    exact conj_diff _ _ (hcol u v huv)
  · rintro ⟨c, f, hc1, -, hf, hadj⟩
    refine ⟨fun v => f v 0, fun u v huv heq => ?_⟩
    obtain ⟨g, hg⟩ := hadj u v huv
    have : f u = f v := eq_of_cube _ _ (hf u) (hf v) heq
    rw [this, mul_inv_cancel, mul_one, mul_inv_cancel] at hg
    exact hc1 hg.symm
