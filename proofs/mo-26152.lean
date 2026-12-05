import OMAStatements.S_mo_26152

-- Problem: A solver of a noisy system containing pairs of very similar linear equations, this is not about accurate solving of ill-cond. s.
-- Upstream: formal-conjectures statements/mo-26152.lean:0 (declaration OMA.S_mo_26152.main)
-- Credit: @SeonIkJeon (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped BigOperators Matrix
open OMA.S_mo_26152

theorem OMA.half (m d : ℕ) (B C : Matrix (Fin m) (Fin d) ℝ) :
    (Bᵀ * C).det = ∑ f : Fin d → Fin m, (B.submatrix f id).det * ∏ i, C (f i) i := by
  rw [Matrix.det_apply']
  have h : ∀ σ : Equiv.Perm (Fin d), ∏ i, (Bᵀ * C) (σ i) i
      = ∑ f : Fin d → Fin m, ∏ i, (B (f i) (σ i) * C (f i) i) := by
    intro σ
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.prod_univ_sum]
    simp [Fintype.piFinset_univ]
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Matrix.det_transpose, Matrix.det_apply', Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id, Finset.prod_mul_distrib]
  ring

theorem OMA.cb (m d : ℕ) (B C : Matrix (Fin m) (Fin d) ℝ) :
    ∑ f : Fin d → Fin m, (B.submatrix f id).det * (C.submatrix f id).det
      = (d.factorial : ℝ) * (Bᵀ * C).det := by
  have key : ∀ τ : Equiv.Perm (Fin d), (Bᵀ * C).det
      = ∑ f : Fin d → Fin m, (B.submatrix f id).det
          * (((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i, C (f (τ i)) i) := by
    intro τ
    rw [OMA.half]
    rw [← Equiv.sum_comp (Equiv.arrowCongr τ.symm (Equiv.refl (Fin m)))]
    refine Finset.sum_congr rfl fun f _ => ?_
    have e : B.submatrix ((Equiv.arrowCongr τ.symm (Equiv.refl (Fin m))) f) id
        = (B.submatrix f id).submatrix τ id := by
      ext i j
      simp [Equiv.arrowCongr]
    rw [e, Matrix.det_permute]
    simp only [Equiv.arrowCongr, Equiv.coe_fn_mk, Equiv.symm_symm, Equiv.coe_refl,
      Function.comp_apply, id]
    ring
  have hc : (d.factorial : ℝ) * (Bᵀ * C).det = ∑ τ : Equiv.Perm (Fin d), (Bᵀ * C).det := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm]
  rw [hc, Finset.sum_congr rfl fun τ _ => key τ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_sum, Matrix.det_apply' (C.submatrix f id)]
  rfl

theorem OMA.upd (m d : ℕ) (A : Matrix (Fin m) (Fin d) ℝ) (y : Fin m → ℝ) (j : Fin d) :
    (Aᵀ * A).updateCol j (Aᵀ *ᵥ y) = Aᵀ * A.updateCol j y := by
  ext i k
  by_cases h : k = j
  · subst h
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply, h]

theorem OMA.subupd (m d : ℕ) (A : Matrix (Fin m) (Fin d) ℝ) (y : Fin m → ℝ) (j : Fin d)
    (f : Fin d → Fin m) :
    (A.updateCol j y).submatrix f id = (A.submatrix f id).updateCol j (y ∘ f) := by
  ext i k
  by_cases h : k = j
  · subst h
    simp
  · simp [h]

theorem OMA.term (d : ℕ) (N : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (j : Fin d) :
    N.det ^ 2 * (N⁻¹ *ᵥ b) j = N.det * (N.updateCol j b).det := by
  by_cases h : N.det = 0
  · simp [h]
  · have h1 := Matrix.det_smul_inv_mulVec_eq_cramer N b (isUnit_iff_ne_zero.mpr h)
    have h2 := congrFun h1 j
    rw [Matrix.cramer_apply] at h2
    rw [← h2]
    simp
    ring

theorem OMA.part2 (m d : ℕ) (A : Matrix (Fin m) (Fin d) ℝ) (y : Fin m → ℝ)
    (hdet : (Aᵀ * A).det ≠ 0) (j : Fin d) :
    ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y)) j =
      (∑ f : Fin d → Fin m, (A.submatrix f id).det ^ 2 *
          ((A.submatrix f id)⁻¹ *ᵥ (y ∘ f)) j) /
        (∑ f : Fin d → Fin m, (A.submatrix f id).det ^ 2) := by
  have hcb1 := OMA.cb m d A A
  have hcb2 := OMA.cb m d A (A.updateCol j y)
  have hnum : ∑ f : Fin d → Fin m, (A.submatrix f id).det ^ 2 *
      ((A.submatrix f id)⁻¹ *ᵥ (y ∘ f)) j
      = (d.factorial : ℝ) * ((Aᵀ * A).updateCol j (Aᵀ *ᵥ y)).det := by
    rw [OMA.upd, ← hcb2]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [OMA.term, OMA.subupd]
  have hden : ∑ f : Fin d → Fin m, (A.submatrix f id).det ^ 2
      = (d.factorial : ℝ) * (Aᵀ * A).det := by
    rw [← hcb1]
    exact Finset.sum_congr rfl fun f _ => sq _
  have hX : (Aᵀ * A).det * ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y)) j
      = ((Aᵀ * A).updateCol j (Aᵀ *ᵥ y)).det := by
    have t := OMA.term d (Aᵀ * A) (Aᵀ *ᵥ y) j
    rw [sq, mul_assoc] at t
    exact mul_left_cancel₀ hdet t
  have hf : (d.factorial : ℝ) ≠ 0 := by positivity
  rw [hnum, hden, ← hX]
  field_simp

theorem OMA.dotc (m : ℕ) (u v : Fin m → ℝ) : dot u v = dot v u := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem OMA.hP (m : ℕ) (a u b v : Fin m → ℝ) :
    ∑ i, ∑ j, (a i * u i) * (b j * v j) = dot a u * dot b v := by
  unfold dot
  rw [Finset.sum_mul_sum]

theorem OMA.hW (m : ℕ) (a b u v : Fin m → ℝ) :
    ∑ i, ∑ j, wedge a b i j * wedge u v i j
      = 2 * (dot a u * dot b v - dot a v * dot b u) := by
  have ex : ∀ i j : Fin m, wedge a b i j * wedge u v i j
      = (a i * u i) * (b j * v j) - (a i * v i) * (b j * u j)
        - (b i * u i) * (a j * v j) + (b i * v i) * (a j * u j) := by
    intro i j
    unfold wedge
    ring
  simp only [ex, Finset.sum_add_distrib, Finset.sum_sub_distrib, OMA.hP]
  ring

theorem OMA.hmass (m : ℕ) (a b : Fin m → ℝ) :
    mass a b = 2 * (dot a a * dot b b - dot a b ^ 2) := by
  unfold mass
  simp only [sq]
  rw [OMA.hW, OMA.dotc m b a]

theorem OMA.havg (m : ℕ) (a b u v : Fin m → ℝ) :
    average a b u v = 2 * (dot a u * dot b v - dot a v * dot b u) / mass a b := by
  unfold average
  congr 1
  rw [← OMA.hW]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : wedge a b i j = 0
  · simp [h]
  · field_simp

theorem OMA.hlossq (m : ℕ) (a b y : Fin m → ℝ) (s t : ℝ) :
    loss (fun i => a i * s + b i * t) y
      = s ^ 2 * dot a a + 2 * s * t * dot a b + t ^ 2 * dot b b
        - 2 * s * dot a y - 2 * t * dot b y + dot y y := by
  have ex : ∀ i : Fin m, (a i * s + b i * t - y i) ^ 2
      = s ^ 2 * (a i * a i) + 2 * s * t * (a i * b i) + t ^ 2 * (b i * b i)
        - 2 * s * (a i * y i) - 2 * t * (b i * y i) + y i * y i := by
    intro i
    ring
  unfold loss dot
  simp only [ex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem OMA.hq (m : ℕ) (a b : Fin m → ℝ) (p q : ℝ) :
    0 ≤ p ^ 2 * dot a a + 2 * p * q * dot a b + q ^ 2 * dot b b := by
  have ex : ∀ i : Fin m, (a i * p + b i * q) ^ 2
      = p ^ 2 * (a i * a i) + 2 * p * q * (a i * b i) + q ^ 2 * (b i * b i) := by
    intro i
    ring
  have h : ∑ i : Fin m, (a i * p + b i * q) ^ 2
      = p ^ 2 * dot a a + 2 * p * q * dot a b + q ^ 2 * dot b b := by
    unfold dot
    simp only [ex, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← h]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem OMA.part3 (m d : ℕ) (A : Fin m → Fin d → ℝ) (x : Fin d → ℝ) (y : Fin m → ℝ)
    (hn : ∀ j, (∑ i, (prediction A x i - y i) * A i j) = 0) (h : Fin d → ℝ) :
    loss (prediction A (x+h)) y
      = loss (prediction A x) y + dot (prediction A h) (prediction A h) := by
  have hadd : ∀ i, prediction A (x+h) i = prediction A x i + prediction A h i := by
    intro i
    simp only [prediction, dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hc : ∑ i, (prediction A x i - y i) * prediction A h i = 0 := by
    have e : ∀ i, (prediction A x i - y i) * prediction A h i
        = ∑ j, h j * ((prediction A x i - y i) * A i j) := by
      intro i
      have e2 : prediction A h i = ∑ j, A i j * h j := rfl
      rw [e2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hn, mul_zero, Finset.sum_const_zero]
  have ex : ∀ i, (prediction A x i + prediction A h i - y i) ^ 2
      = (prediction A x i - y i) ^ 2 + 2 * ((prediction A x i - y i) * prediction A h i)
        + prediction A h i * prediction A h i := by
    intro i
    ring
  unfold loss dot
  simp only [hadd, ex, Finset.sum_add_distrib, ← Finset.mul_sum, hc]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_26152.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m a b y hmass x₁ x₂ s t
    have hΔ := OMA.hmass m a b
    have hpos : 0 < dot a a * dot b b - dot a b ^ 2 := by linarith
    have hne : dot a a * dot b b - dot a b ^ 2 ≠ 0 := hpos.ne'
    have h1 : x₁ = (dot a y * dot b b - dot a b * dot b y)
        / (dot a a * dot b b - dot a b ^ 2) := by
      show average a b y b = _
      rw [OMA.havg, hΔ]
      field_simp
    have h2 : x₂ = (dot a a * dot b y - dot a y * dot a b)
        / (dot a a * dot b b - dot a b ^ 2) := by
      show average a b a y = _
      rw [OMA.havg, hΔ, OMA.dotc m b a]
      field_simp
    have N1 : dot a a * x₁ + dot a b * x₂ = dot a y := by
      rw [h1, h2]
      field_simp
      ring
    have N2 : dot a b * x₁ + dot b b * x₂ = dot b y := by
      rw [h1, h2, ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hne]
      ring
    have hq := OMA.hq m a b (s - x₁) (t - x₂)
    rw [OMA.hlossq, OMA.hlossq]
    have e : (s ^ 2 * dot a a + 2 * s * t * dot a b + t ^ 2 * dot b b
          - 2 * s * dot a y - 2 * t * dot b y + dot y y)
        - (x₁ ^ 2 * dot a a + 2 * x₁ * x₂ * dot a b + x₂ ^ 2 * dot b b
          - 2 * x₁ * dot a y - 2 * x₂ * dot b y + dot y y)
        = (s - x₁) ^ 2 * dot a a + 2 * (s - x₁) * (t - x₂) * dot a b
          + (t - x₂) ^ 2 * dot b b := by
      linear_combination (2 * (s - x₁)) * N1 + (2 * (t - x₂)) * N2
    linarith
  · intro m d A y hdet j
    exact OMA.part2 m d A y hdet j
  · intro m d A x y hn h
    have h3 := OMA.part3 m d A x y hn h
    refine ⟨h3, ?_⟩
    intro k E hk hk2 hE
    rw [le_div_iff₀ hk]
    linarith
