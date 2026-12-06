import OMAStatements.S_mo_439620

-- Problem: Practical symmetric equivalent to QR factorization updates
-- Upstream: formal-conjectures statements/mo-439620.lean:0 (declaration OMA.S_mo_439620.main)
-- Credit: @SeonIkJeon (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Matrix Finset
open scoped Matrix.Norms.Frobenius Matrix
open OMA.S_mo_439620

theorem OMA.hsym (n : ℕ) (Q R : Mat n) : lifted Q R = symmetricPart (Q*R) := by
  have h : exchange n * stack Q R = fromRows R Qᵀ := by
    ext (i|i) j <;>
      simp [exchange, stack, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  unfold lifted symmetricPart
  rw [h]
  unfold stack
  rw [transpose_fromRows, fromCols_mul_fromRows, transpose_transpose, transpose_mul]

theorem OMA.hhalf (n : ℕ) (M : Mat n) : (1/2:ℝ) • (M + M) = M := by
  ext i j
  simp
  ring

theorem OMA.hT (n : ℕ) (X : Mat n) : (symmetricPart X)ᵀ = symmetricPart X := by
  unfold symmetricPart
  rw [transpose_smul, transpose_add, transpose_transpose, add_comm]

theorem OMA.hnorm (n : ℕ) (X : Mat n) : ‖symmetricPart X‖ ≤ ‖X‖ := by
  have ht : ‖Xᵀ‖ = ‖X‖ := Matrix.frobenius_norm_transpose X
  have h := norm_add_le X Xᵀ
  rw [ht] at h
  unfold symmetricPart
  rw [norm_smul]
  norm_num
  linarith

theorem OMA.hsub (n : ℕ) (X Y : Mat n) :
    symmetricPart (X - Y) = symmetricPart X - symmetricPart Y := by
  unfold symmetricPart
  rw [transpose_sub, ← smul_sub]
  congr 1
  abel

theorem OMA.hadd (n : ℕ) (X Y : Mat n) :
    symmetricPart (X + Y) = symmetricPart X + symmetricPart Y := by
  unfold symmetricPart
  rw [transpose_add, ← smul_add]
  congr 1
  abel

theorem OMA.hrs (n : ℕ) (c : ℝ) (v : Fin n → ℝ) :
    symmetricPart (rankStep c v) = rankStep c v := by
  have h : (rankStep c v)ᵀ = rankStep c v := by
    ext i j
    simp [rankStep, vecMulVec_apply, mul_comm]
  unfold symmetricPart
  rw [h]
  exact OMA.hhalf n _

theorem OMA.hrep (n : ℕ) (x r : Fin n → ℝ) (i j : Fin n) :
    repair x r i j = (1/(x ⬝ᵥ x)) * (r i * x j) + (1/(x ⬝ᵥ x)) * (x i * r j)
      - ((x ⬝ᵥ r)/(x ⬝ᵥ x)^2) * (x i * x j) := by
  simp [repair, vecMulVec_apply]

theorem OMA.hL (n : ℕ) (a b c d : Fin n → ℝ) :
    ∑ i, ∑ j, (a i * b j) * (c i * d j) = (a ⬝ᵥ c) * (b ⬝ᵥ d) := by
  rw [dotProduct, dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem OMA.hM (n : ℕ) (a b : Fin n → ℝ) (D : Mat n) :
    ∑ i, ∑ j, (a i * b j) * D i j = a ⬝ᵥ (D *ᵥ b) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem OMA.hHx (n : ℕ) (x r : Fin n → ℝ) (hx : x ⬝ᵥ x ≠ 0) : repair x r *ᵥ x = r := by
  ext i
  have e : (repair x r *ᵥ x) i = (1/(x ⬝ᵥ x)) * (r i * (x ⬝ᵥ x)) + (1/(x ⬝ᵥ x)) * (x i * (r ⬝ᵥ x))
      - ((x ⬝ᵥ r)/(x ⬝ᵥ x)^2) * (x i * (x ⬝ᵥ x)) := by
    simp only [mulVec, dotProduct, OMA.hrep, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, dotProduct_comm r x]
  field_simp
  ring

theorem OMA.hHT (n : ℕ) (x r : Fin n → ℝ) : (repair x r)ᵀ = repair x r := by
  ext i j
  rw [transpose_apply, OMA.hrep, OMA.hrep]
  ring

theorem OMA.hHH (n : ℕ) (x r : Fin n → ℝ) (hx : x ⬝ᵥ x ≠ 0) :
    innerF (repair x r) (repair x r)
      = 2*(r ⬝ᵥ r)/(x ⬝ᵥ x)-((x ⬝ᵥ r)/(x ⬝ᵥ x))^2 := by
  have ex : ∀ i j : Fin n, repair x r i j * repair x r i j
      = (1/(x ⬝ᵥ x))^2 * ((r i * x j) * (r i * x j))
        + (1/(x ⬝ᵥ x))^2 * ((r i * x j) * (x i * r j))
        + (1/(x ⬝ᵥ x))^2 * ((x i * r j) * (r i * x j))
        + (1/(x ⬝ᵥ x))^2 * ((x i * r j) * (x i * r j))
        - (1/(x ⬝ᵥ x)) * ((x ⬝ᵥ r)/(x ⬝ᵥ x)^2) * ((r i * x j) * (x i * x j))
        - (1/(x ⬝ᵥ x)) * ((x ⬝ᵥ r)/(x ⬝ᵥ x)^2) * ((x i * r j) * (x i * x j))
        - (1/(x ⬝ᵥ x)) * ((x ⬝ᵥ r)/(x ⬝ᵥ x)^2) * ((x i * x j) * (r i * x j))
        - (1/(x ⬝ᵥ x)) * ((x ⬝ᵥ r)/(x ⬝ᵥ x)^2) * ((x i * x j) * (x i * r j))
        + ((x ⬝ᵥ r)/(x ⬝ᵥ x)^2)^2 * ((x i * x j) * (x i * x j)) := by
    intro i j
    rw [OMA.hrep]
    ring
  unfold innerF
  simp only [ex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, OMA.hL]
  rw [dotProduct_comm r x]
  field_simp
  ring

theorem OMA.hmin (n : ℕ) (x r : Fin n → ℝ) (hx : x ⬝ᵥ x ≠ 0) (A : Mat n) (hA : Aᵀ = A)
    (hAx : A *ᵥ x = r) : innerF (repair x r) (repair x r) ≤ innerF A A := by
  have hDT : (A - repair x r)ᵀ = A - repair x r := by
    rw [transpose_sub, hA, OMA.hHT]
  have hDx : (A - repair x r) *ᵥ x = 0 := by
    rw [sub_mulVec, hAx, OMA.hHx n x r hx, sub_self]
  have hxD : x ᵥ* (A - repair x r) = 0 := by
    rw [← mulVec_transpose, hDT, hDx]
  have hHD : innerF (repair x r) (A - repair x r) = 0 := by
    have ex : ∀ i j : Fin n, repair x r i j * (A - repair x r) i j
        = (1/(x ⬝ᵥ x)) * ((r i * x j) * (A - repair x r) i j)
          + (1/(x ⬝ᵥ x)) * ((x i * r j) * (A - repair x r) i j)
          - ((x ⬝ᵥ r)/(x ⬝ᵥ x)^2) * ((x i * x j) * (A - repair x r) i j) := by
      intro i j
      rw [OMA.hrep]
      ring
    unfold innerF
    simp only [ex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, OMA.hM]
    rw [hDx, dotProduct_mulVec x, hxD]
    simp
  have hDD : 0 ≤ innerF (A - repair x r) (A - repair x r) := by
    unfold innerF
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have e : innerF A A = innerF (repair x r) (repair x r)
      + 2 * innerF (repair x r) (A - repair x r)
      + innerF (A - repair x r) (A - repair x r) := by
    unfold innerF
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [Matrix.sub_apply]
      ring
  rw [e, hHD]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_439620.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n Q R
    refine ⟨OMA.hsym n Q R, ?_, ?_⟩
    · rw [OMA.hsym, OMA.hT]
    · intro h
      rw [OMA.hsym]
      unfold symmetricPart
      rw [h]
      exact OMA.hhalf n _
  · intro n A B c v
    have e : symmetricPart B-(symmetricPart A+rankStep c v)
        = symmetricPart (B-(A+rankStep c v)) := by
      rw [OMA.hsub, OMA.hadd, OMA.hrs]
    rw [e]
    exact OMA.hnorm n _
  · intro n E κ h x y
    have e : x ⬝ᵥ (symmetricPart E *ᵥ y)
        = (1/2)*(x ⬝ᵥ (E *ᵥ y)) + (1/2)*(y ⬝ᵥ (E *ᵥ x)) := by
      have t : x ⬝ᵥ (Eᵀ *ᵥ y) = y ⬝ᵥ (E *ᵥ x) := by
        rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      unfold symmetricPart
      rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, t]
      simp
      ring
    have h1 := h x y
    have h2 : |y ⬝ᵥ (E *ᵥ x)| ≤ κ*Real.sqrt (x ⬝ᵥ x)*Real.sqrt (y ⬝ᵥ y) := by
      have := h y x
      linarith
    rw [e, abs_le]
    rw [abs_le] at h1 h2
    constructor <;> linarith
  · intro n A Q R v c δ hA hQ t
    induction t with
    | zero => simp
    | succ t ih =>
      have key : lifted (Q (t+1)) (R (t+1)) - A (t+1)
          = symmetricPart (Q (t+1)*R (t+1) - (Q t*R t+rankStep (c t) (v t)))
            + (lifted (Q t) (R t) - A t) := by
        rw [OMA.hsym, OMA.hsym, hA t, OMA.hsub, OMA.hadd, OMA.hrs]
        abel
      have h1 := norm_add_le (symmetricPart (Q (t+1)*R (t+1) - (Q t*R t+rankStep (c t) (v t))))
        (lifted (Q t) (R t) - A t)
      have h2 := OMA.hnorm n (Q (t+1)*R (t+1) - (Q t*R t+rankStep (c t) (v t)))
      have h3 := hQ t
      rw [key, Finset.sum_range_succ]
      linarith
  · intro n Q R x y hx S r H
    refine ⟨?_, ?_, OMA.hHH n x r hx⟩
    · rw [transpose_add, OMA.hHT]
      congr 1
      show (lifted Q R)ᵀ = lifted Q R
      rw [OMA.hsym, OMA.hT]
    · rw [add_mulVec, OMA.hHx n x r hx]
      simp [r]
  · intro n x r hx A hA hAx
    exact OMA.hmin n x r hx A hA hAx
