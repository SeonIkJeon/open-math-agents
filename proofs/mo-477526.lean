import OMAStatements.S_mo_477526
import Mathlib

open MeasureTheory

namespace OMA.P_mo_477526

open OMA.S_mo_477526

theorem aux0 (w C : ℝ) (hw : w ≠ 0) : C = C * (w * 1) / w := by
  rw [mul_one, mul_div_assoc, div_self hw, mul_one]

theorem aux1 (w S d : ℝ) (hw : w ≠ 0) (hd : w * w = d) : d * (S / w) = S * (w * 1) := by
  subst hd; field_simp

theorem aux2 (w S d : ℝ) (hw : w ≠ 0) (hd : w * w = -d) : d * (S / w) = -S * (w * 1) := by
  have e : d = -(w * w) := by linarith
  subst e; field_simp

theorem sc (d : ℝ) :
    (∀ t, HasDerivAt (sinLike d) (cosLike d t) t) ∧
    (∀ t, HasDerivAt (cosLike d) (d * sinLike d t) t) ∧
    sinLike d 0 = 0 ∧ cosLike d 0 = 1 := by
  unfold sinLike cosLike
  rcases lt_trichotomy 0 d with h | h | h
  · have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 h).ne'
    have hd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt h.le
    rw [if_pos h, if_pos h]
    refine ⟨fun t => ?_, fun t => ?_, by simp, by simp⟩
    · exact ((((hasDerivAt_id' t).const_mul (Real.sqrt d)).sinh).div_const
        (Real.sqrt d)).congr_deriv (aux0 _ _ hs).symm
    · exact (((hasDerivAt_id' t).const_mul (Real.sqrt d)).cosh).congr_deriv
        (aux1 _ _ _ hs hd).symm
  · subst h
    rw [if_neg (lt_irrefl 0), if_pos rfl, if_neg (lt_irrefl 0), if_pos rfl]
    refine ⟨fun t => hasDerivAt_id t, fun t => ?_, rfl, rfl⟩
    simpa using hasDerivAt_const t (1 : ℝ)
  · have hn : ¬ (0 < d) := not_lt.2 h.le
    have hs : Real.sqrt (-d) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 h)).ne'
    have hd : Real.sqrt (-d) * Real.sqrt (-d) = -d := Real.mul_self_sqrt (neg_pos.2 h).le
    rw [if_neg hn, if_neg h.ne, if_neg hn, if_neg h.ne]
    refine ⟨fun t => ?_, fun t => ?_, by simp, by simp⟩
    · exact ((((hasDerivAt_id' t).const_mul (Real.sqrt (-d))).sin).div_const
        (Real.sqrt (-d))).congr_deriv (aux0 _ _ hs).symm
    · exact (((hasDerivAt_id' t).const_mul (Real.sqrt (-d))).cos).congr_deriv
        (aux2 _ _ _ hs hd).symm

theorem damp (q t : ℝ) : HasDerivAt (damping q) ((-q / 2) * damping q t) t := by
  unfold damping
  exact (((hasDerivAt_id' t).const_mul (-q / 2)).exp).congr_deriv (by ring)

theorem imp (β q t : ℝ) : HasDerivAt (impulse β q) (impulseSlope β q t) t := by
  have h : HasDerivAt (impulse β q) _ t := (damp q t).mul ((sc (discriminant β q)).1 t)
  exact h.congr_deriv (by unfold impulseSlope; ring)

theorem slope (β q t : ℝ) :
    HasDerivAt (impulseSlope β q) (-q * impulseSlope β q t - β * impulse β q t) t := by
  have h : HasDerivAt (impulseSlope β q) _ t := (damp q t).mul
    (((sc (discriminant β q)).2.1 t).sub (((sc (discriminant β q)).1 t).const_mul (q / 2)))
  exact h.congr_deriv (by unfold impulseSlope impulse discriminant; ring)

theorem impCont (β q : ℝ) : Continuous (impulse β q) :=
  continuous_iff_continuousAt.2 fun t => (imp β q t).continuousAt

theorem intD (β q t : ℝ) : HasDerivAt (impulseIntegral β q) (impulse β q t) t := by
  unfold impulseIntegral
  exact intervalIntegral.integral_hasDerivAt_right ((impCont β q).intervalIntegrable _ _)
    ((impCont β q).stronglyMeasurableAtFilter _ _) (impCont β q).continuousAt

theorem key (β q t : ℝ) :
    impulseSlope β q t + q * impulse β q t + β * impulseIntegral β q t = 1 := by
  have hd : ∀ s, HasDerivAt
      (fun s => impulseSlope β q s + q * impulse β q s + β * impulseIntegral β q s) 0 s := by
    intro s
    exact (((slope β q s).add ((imp β q s).const_mul q)).add
      ((intD β q s).const_mul β)).congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [hc]
  have s0 := (sc (discriminant β q)).2.2
  simp [impulseSlope, impulse, impulseIntegral, damping, s0.1, s0.2]

theorem rateD (β q t : ℝ) : HasDerivAt (rateLoading β q) (riskLoading β q t - 1) t := by
  have h : HasDerivAt (rateLoading β q) _ t := ((imp β q t).neg).sub ((intD β q t).const_mul q)
  exact h.congr_deriv (by unfold riskLoading; linear_combination -key β q t)

theorem riskD (β q t : ℝ) :
    HasDerivAt (riskLoading β q) (-β * rateLoading β q t - q * riskLoading β q t) t := by
  have h : HasDerivAt (riskLoading β q) _ t := (intD β q t).const_mul β
  exact h.congr_deriv (by unfold rateLoading riskLoading; ring)

theorem rateCont (β q : ℝ) : Continuous (rateLoading β q) :=
  continuous_iff_continuousAt.2 fun t => (rateD β q t).continuousAt

theorem riskCont (β q : ℝ) : Continuous (riskLoading β q) :=
  continuous_iff_continuousAt.2 fun t => (riskD β q t).continuousAt

theorem lsCont (α β q ρ : ℝ) : Continuous (levelSlope α β q ρ) := by
  unfold levelSlope
  have a := rateCont β q
  have b := riskCont β q
  fun_prop

theorem levelD (α β q ρ t : ℝ) : HasDerivAt (level α β q ρ) (levelSlope α β q ρ t) t := by
  unfold level
  exact intervalIntegral.integral_hasDerivAt_right ((lsCont α β q ρ).intervalIntegrable _ _)
    ((lsCont α β q ρ).stronglyMeasurableAtFilter _ _) (lsCont α β q ρ).continuousAt

theorem zero (β q : ℝ) : rateLoading β q 0 = 0 ∧ riskLoading β q 0 = 0 := by
  have s0 := (sc (discriminant β q)).2.2
  simp [rateLoading, riskLoading, impulse, impulseIntegral, s0.1]

theorem dx (α β q ρ T y t x : ℝ) : HasDerivAt (fun a => price α β q ρ T a y t)
    (rateLoading β q (T - t) * price α β q ρ T x y t) x := by
  unfold price
  exact (((((hasDerivAt_id' x).mul_const (rateLoading β q (T - t))).const_add
    (level α β q ρ (T - t))).add_const (y * riskLoading β q (T - t))).exp).congr_deriv (by ring)

theorem dy (α β q ρ T x t y : ℝ) : HasDerivAt (fun a => price α β q ρ T x a t)
    (riskLoading β q (T - t) * price α β q ρ T x y t) y := by
  unfold price
  exact ((((hasDerivAt_id' y).mul_const (riskLoading β q (T - t))).const_add
    (level α β q ρ (T - t) + x * rateLoading β q (T - t))).exp).congr_deriv (by ring)

theorem dt (α β q ρ T x y t : ℝ) : HasDerivAt (fun s => price α β q ρ T x y s)
    (-(levelSlope α β q ρ (T - t) + x * (riskLoading β q (T - t) - 1) +
      y * (-β * rateLoading β q (T - t) - q * riskLoading β q (T - t))) *
      price α β q ρ T x y t) t := by
  unfold price
  have hT : HasDerivAt (fun s : ℝ => T - s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub T
  have h1 : HasDerivAt (fun s => level α β q ρ (T - s)) (levelSlope α β q ρ (T - t) * -1) t :=
    (levelD α β q ρ (T - t)).comp t hT
  have h2 : HasDerivAt (fun s => rateLoading β q (T - s)) ((riskLoading β q (T - t) - 1) * -1) t :=
    (rateD β q (T - t)).comp t hT
  have h3 : HasDerivAt (fun s => riskLoading β q (T - s))
      ((-β * rateLoading β q (T - t) - q * riskLoading β q (T - t)) * -1) t :=
    (riskD β q (T - t)).comp t hT
  have h : HasDerivAt (fun s => Real.exp (level α β q ρ (T - s) + x * rateLoading β q (T - s) +
      y * riskLoading β q (T - s))) _ t := ((h1.add (h2.const_mul x)).add (h3.const_mul y)).exp
  exact h.congr_deriv (by simp only [Pi.add_apply]; ring)

end OMA.P_mo_477526

open OMA.S_mo_477526 OMA.P_mo_477526 in
theorem OMA.solution : type_of% @OMA.S_mo_477526.main := by
  intro α β q ρ T
  refine ⟨fun x y => ?_, fun x y t => Real.exp_pos _, fun x y t => ?_⟩
  · have z := zero β q
    simp [price, level, z.1, z.2]
  · unfold pdeResidual
    have e1 : (fun b => deriv (fun a => price α β q ρ T a y t) b) =
        fun b => rateLoading β q (T - t) * price α β q ρ T b y t :=
      funext fun b => (dx α β q ρ T y t b).deriv
    have e2 : (fun a => deriv (fun b => price α β q ρ T a b t) y) =
        fun a => riskLoading β q (T - t) * price α β q ρ T a y t :=
      funext fun a => (dy α β q ρ T a t y).deriv
    have e3 : (fun b => deriv (fun a => price α β q ρ T x a t) b) =
        fun b => riskLoading β q (T - t) * price α β q ρ T x b t :=
      funext fun b => (dy α β q ρ T x t b).deriv
    rw [(dt α β q ρ T x y t).deriv]
    rw [show (fun a => deriv (fun b => price α β q ρ T b y t) a) = _ from e1, e2,
      show (fun a => deriv (fun b => price α β q ρ T x b t) a) = _ from e3]
    rw [((dx α β q ρ T y t x).const_mul _).deriv, ((dx α β q ρ T y t x).const_mul _).deriv,
      ((dy α β q ρ T x t y).const_mul _).deriv, (dx α β q ρ T y t x).deriv,
      (dy α β q ρ T x t y).deriv]
    unfold levelSlope
    ring
