import OMAStatements.S_oeis_a238736
import Mathlib

namespace OMA.P_oeis_a238736

open OMA.S_oeis_a238736

/-- half companion Pell numbers -/
def H (n : ℕ) : ℤ := pell (n + 1) - pell n

theorem pell_succ (n : ℕ) : pell (n + 1) = pell n + H n := by unfold H; ring

theorem H_succ (n : ℕ) : H (n + 1) = H n + 2 * pell n := by
  unfold H
  rw [show pell (n + 1 + 1) = 2 * pell (n + 1) + pell n from rfl]
  ring

theorem bal (n : ℕ) : balancing n = pell n * H n ∧ balancing (n + 1) = pell (n + 1) * H (n + 1) := by
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [show balancing (n + 1 + 1) = 6 * balancing (n + 1) - balancing n from rfl, ih.1, ih.2,
      H_succ (n + 1), pell_succ (n + 1), H_succ n, pell_succ n]
    ring

theorem norm (n : ℕ) : H n ^ 2 - 2 * pell n ^ 2 = (-1) ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [H_succ, pell_succ, pow_succ (-1 : ℤ), ← ih]
    ring

theorem pw (n : ℕ) : ((⟨1, 1⟩ : ℤ√2)) ^ n = ⟨H n, pell n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih, H_succ, pell_succ]
    ext <;> simp
    all_goals ring

theorem sq (k : ℕ) : ((⟨0, 1⟩ : ℤ√2)) ^ (2 * k + 1) = ⟨0, 2 ^ k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, pow_succ, pow_succ, ih]
    ext <;> simp
    all_goals ring

theorem frob (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    (p : ℤ) ∣ H p - 1 ∧ (p : ℤ) ∣ pell p - 2 ^ (p / 2) := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (1 : ℤ√2) ⟨0, 1⟩
  have e : (1 : ℤ√2) + ⟨0, 1⟩ = ⟨1, 1⟩ := by ext <;> simp
  have hodd : p = 2 * (p / 2) + 1 := by
    have := hp.eq_one_or_self_of_dvd 2
    have := hp.two_le
    omega
  rw [e, pw, one_pow] at hr
  rw [hodd] at hr
  rw [sq] at hr
  rw [← hodd] at hr
  have h1 := congrArg Zsqrtd.re hr
  have h2 := congrArg Zsqrtd.im hr
  simp at h1 h2
  exact ⟨⟨2 * r.im, by rw [h1]; ring⟩, ⟨r.re, by rw [h2]; ring⟩⟩

theorem euler (p : ℕ) (hp : p.Prime) :
    (p : ℤ) ∣ 2 ^ (p / 2) - jacobiSym 2 p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h := legendreSym.eq_pow p 2
  rw [jacobiSym.legendreSym.to_jacobiSym] at h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [h]
  simp

theorem jac (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : jacobiSym 2 p = 1 ∨ jacobiSym 2 p = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  have hne : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast h)
    exact h2 this
  rcases legendreSym.eq_one_or_neg_one p hne with h | h <;> simp [h]

/-- the index `m = p - (2/p)` together with `p ∣ P_m` and `p ∤ H_m` -/
theorem core (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    (p : ℤ) ∣ pell ((p : ℤ) - jacobiSym 2 p).toNat := by
  obtain ⟨fH, fP⟩ := frob p hp h2
  have he := euler p hp
  have hp1 : 1 ≤ p := hp.one_le
  rcases jac p hp h2 with h | h
  · rw [h] at he ⊢
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have e : ((q + 1 : ℕ) : ℤ) - 1 = (q : ℕ) := by push_cast; ring
    rw [e, Int.toNat_natCast]
    have h1 := pell_succ q
    have h3 := H_succ q
    rw [h1] at fP
    rw [h3] at fH
    have := dvd_sub (dvd_sub fH fP) he
    have e2 : pell q = H q + 2 * pell q - 1 - (pell q + H q - 2 ^ ((q + 1) / 2)) -
        (2 ^ ((q + 1) / 2) - 1) := by ring
    rw [e2]
    exact this
  · rw [h] at he ⊢
    have e : ((p : ℕ) : ℤ) - -1 = ((p + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, Int.toNat_natCast, pell_succ]
    have := dvd_add (dvd_add fP he) fH
    have e2 : pell p + H p = pell p - 2 ^ (p / 2) + (2 ^ (p / 2) - -1) + (H p - 1) := by ring
    rw [e2]
    exact this

theorem j8 (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : jacobiSym 8 p = jacobiSym 2 p := by
  rw [show (8 : ℤ) = 2 * (2 * 2) by norm_num, jacobiSym.mul_left, jacobiSym.mul_left]
  rcases jac p hp h2 with h | h <;> rw [h] <;> norm_num

theorem ndvd (p : ℕ) (hp : p.Prime) (m : ℕ) (h : (p : ℤ) ∣ pell m) : ¬ (p : ℤ) ∣ H m := by
  intro hH
  have h1 : (p : ℤ) ∣ H m ^ 2 - 2 * pell m ^ 2 :=
    dvd_sub (dvd_pow hH two_ne_zero) (dvd_mul_of_dvd_right (dvd_pow h two_ne_zero) _)
  rw [norm] at h1
  have h3 : (p : ℤ) ∣ 1 := by
    have := dvd_mul_of_dvd_left h1 ((-1 : ℤ) ^ m)
    rwa [← mul_pow, show (-1 : ℤ) * -1 = 1 by norm_num, one_pow] at this
  have := Int.natCast_dvd_natCast.1 (by exact_mod_cast h3 : ((p : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ))
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)

theorem oddcase (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    (p : ℤ) ∣ pell ((p : ℤ) - jacobiSym 2 p).toNat ∧
      (IsBalancingWieferichPrime p ↔
        (p : ℤ) ^ 2 ∣ balancing ((p : ℤ) - jacobiSym 8 p).toNat) := by
  have hc := core p hp h2
  refine ⟨hc, ?_⟩
  rw [j8 p hp h2, (bal _).1]
  unfold IsBalancingWieferichPrime pellQuotient
  generalize ((p : ℤ) - jacobiSym 2 p).toNat = m at hc ⊢
  have hnd := ndvd p hp m hc
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have cop : IsCoprime ((p : ℤ) ^ 2) (H m) :=
    (((Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd).2 hnd).pow_left
  obtain ⟨c, hc'⟩ := hc
  rw [hc', Int.mul_ediv_cancel_left _ hp0]
  constructor
  · rintro ⟨-, d, rfl⟩
    exact ⟨d * H m, by ring⟩
  · intro h
    refine ⟨hp, ?_⟩
    have := cop.dvd_of_dvd_mul_right h
    rw [pow_two] at this
    exact (mul_dvd_mul_iff_left hp0).1 this

end OMA.P_oeis_a238736

open OMA.S_oeis_a238736 OMA.P_oeis_a238736 in
theorem OMA.solution : type_of% @OMA.S_oeis_a238736.main := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · by_cases h2 : p = 2
    · subst h2
      have j2 : jacobiSym 2 2 = 0 := by norm_num
      have j8 : jacobiSym 8 2 = 0 := by norm_num
      rw [j2, j8]
      unfold IsBalancingWieferichPrime pellQuotient
      rw [j2]
      refine ⟨by decide, ?_⟩
      constructor
      · rintro ⟨-, h⟩
        revert h
        decide
      · intro h
        revert h
        decide
    · exact oddcase p hp h2
  · interval_cases p <;> norm_num [IsBalancingWieferichPrime, pellQuotient, pell] <;> decide
