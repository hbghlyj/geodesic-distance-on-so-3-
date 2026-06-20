import Mathlib

open scoped BigOperators
open scoped Real
open scoped Classical

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

/-!
# Geodesic distance on `SO(3)`

This file formalises the statement that the formula
`d_g(A, B) = ‖log(Aᵀ B)‖_F` defines the geodesic distance (the length of the
shortest path) between two rotation matrices `A, B ∈ SO(3)`.

## Faithful representation

* Rotations are `3 × 3` real matrices `R` with `Rᵀ * R = 1` and `det R = 1`
  (`IsSO3`).
* The **Frobenius norm** of a matrix is `frob M = sqrt (∑ i j, (M i j)^2)`.
* For `R ∈ SO(3)` with rotation angle `θ ∈ [0, π]` we have the classical
  identities
  `trace R = 1 + 2 cos θ`  and  `‖log R‖_F = √2 · θ`.
  Hence the right–hand side of the formula `d_g` is the *computable* quantity
  `dG A B = √2 · arccos ((trace (Aᵀ B) - 1) / 2)`,
  which equals `‖log(Aᵀ B)‖_F` for `A, B ∈ SO(3)`. We take this as the
  definition of the formula, so that we never need an (unavailable) Mathlib
  matrix logarithm.
* The **length** of a `C¹` path `γ : ℝ → Mat` over `[0,1]` is the integral of
  the Frobenius norm of its derivative, `pathLen γ = ∫ t in 0..1, frob (γ'(t))`.
  For a curve constrained to the embedded submanifold `SO(3)` this is exactly
  the Riemannian length induced by the ambient Frobenius inner product.
* The **geodesic distance** `geoDist A B` is the infimum of `pathLen γ` over all
  admissible paths from `A` to `B` (i.e. `C¹` curves staying in `SO(3)`).

The main theorem `geoDist_eq` states `geoDist A B = dG A B`, i.e. the formula
indeed computes the length of the shortest path.

## Proof status

`geoDist_eq` is fully reduced to two classical geometric facts, each isolated as a
named lemma:

* `dG_mem_lengthSet` (**achievability / upper bound**): the explicit geodesic
  `t ↦ A · exp (t · X)` realises the distance. This is now proved **in full**.
  Its core, `exists_skew_log` (the surjectivity of `exp : 𝔰𝔬(3) → SO(3)` with
  Frobenius-norm control — the matrix logarithm of a rotation), is derived from
  a complete formal proof of **Rodrigues' formula**
  `exp (θ • hat v) = 1 + sin θ • hat v + (1 - cos θ) • (hat v)^2` (`rodrigues`)
  together with the full **axis extraction** `so3_rodrigues_decomp` (covering the
  generic `0 < θ < π` case, the identity `θ = 0` case, and the `θ = π` case).
* `dG_le_pathLen` (**optimality / lower bound**): no path is shorter. This is now
  proved **in full**. Its mathematical heart, the estimate
  `|trace (R · S)| ≤ √2 · sin θ · ‖S‖_F`, is `trace_mul_skew_le` (with the SO(3)
  axis identity `so3_axis_norm_sq`). Along an admissible path `γ`, writing
  `c t = (trace (Aᵀ γ t) - 1)/2` and `v t = (1/√2) · frob (γ' t)`, the body
  velocity `(γ t)ᵀ γ' t` is skew (`body_velocity_skew`) and the key estimate
  yields the **angular speed bound** `|c'(t)| ≤ √(1 - c(t)²) · v(t)`
  (`path_speed_bound`). The cut-locus subtlety (where `arccos ∘ c` can have
  infinite one-sided derivatives) is handled by the regularised comparison
  lemma `arccos_le_integral_of_speed_bound`: for `a ∈ [0,1)` the function
  `arccos (a · c t)` is genuinely `C¹`, so the fundamental theorem of calculus
  applies (`arccos_mul_le_aux`), and the bound survives the limit `a → 1⁻`.

All ingredients — the reduction of the infimum to these two bounds, the
orthogonal invariance of the Frobenius norm, the closure properties of `SO(3)`,
the construction and analysis of the geodesic curve, the full matrix logarithm
(Rodrigues' formula and axis extraction), the key algebraic estimate, and the
optimality comparison argument — are proved without `sorry`. The theorem
`geoDist_eq` depends only on the standard axioms `propext`, `Classical.choice`,
`Quot.sound`.
-/

namespace SO3Geodesic

open Matrix Real MeasureTheory

/-- `3 × 3` real matrices. -/
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

-- Use the Frobenius norm as the ambient norm on matrices, so that `deriv`,
-- integrals and the topology are all available and compatible with `frob`.
attribute [local instance]
  Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
  Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra

/-- `R` is a rotation matrix: it is special orthogonal. -/
def IsSO3 (R : Mat) : Prop := Rᵀ * R = 1 ∧ R.det = 1

/-- The Frobenius norm `sqrt (∑ i j, (M i j)^2)`. -/
noncomputable def frob (M : Mat) : ℝ := Real.sqrt (∑ i, ∑ j, (M i j) ^ 2)

/-
`frob` coincides with the ambient (Frobenius) norm.
-/
lemma frob_eq_norm (M : Mat) : frob M = ‖M‖ := by
  unfold frob;
  rw [ Matrix.frobenius_norm_def ];
  norm_num [ ← Real.sqrt_eq_rpow ]

/-- The rotation angle of a matrix, read off from its trace via
`trace R = 1 + 2 cos θ`. For `R ∈ SO(3)` this is the genuine angle in `[0, π]`. -/
noncomputable def rotAngle (R : Mat) : ℝ := Real.arccos ((R.trace - 1) / 2)

/-- The formula `d_g(A,B) = ‖log(Aᵀ B)‖_F`, expressed through the rotation angle:
`‖log(Aᵀ B)‖_F = √2 · θ` where `θ = rotAngle (Aᵀ B)`. -/
noncomputable def dG (A B : Mat) : ℝ := Real.sqrt 2 * rotAngle (Aᵀ * B)

/-- The Frobenius length of a path `γ` over `[0,1]`. -/
noncomputable def pathLen (γ : ℝ → Mat) : ℝ := ∫ t in (0:ℝ)..1, frob (deriv γ t)

/-- An admissible path from `A` to `B`: a `C¹` curve that stays in `SO(3)` on
`[0,1]` and joins `A` to `B`. -/
def Admissible (A B : Mat) (γ : ℝ → Mat) : Prop :=
  (∀ t ∈ Set.Icc (0:ℝ) 1, IsSO3 (γ t)) ∧
    ContDiffOn ℝ 1 γ (Set.Icc (0:ℝ) 1) ∧ γ 0 = A ∧ γ 1 = B

/-- The set of lengths of admissible paths from `A` to `B`. -/
def lengthSet (A B : Mat) : Set ℝ := { L | ∃ γ, Admissible A B γ ∧ L = pathLen γ }

/-- The geodesic distance: the infimum of admissible path lengths. -/
noncomputable def geoDist (A B : Mat) : ℝ := sInf (lengthSet A B)

/-! ### Basic properties of the formula `dG`. -/

/-
The Frobenius norm is nonnegative.
-/
lemma frob_nonneg (M : Mat) : 0 ≤ frob M := by
  exact Real.sqrt_nonneg _

/-
`dG A A = 0`.
-/
lemma dG_self (A : Mat) (hA : IsSO3 A) : dG A A = 0 := by
  unfold dG;
  simp +decide [ hA.1, rotAngle ];
  norm_num

/-
`dG` is symmetric.
-/
lemma dG_comm (A B : Mat) : dG A B = dG B A := by
  unfold dG;
  unfold rotAngle;
  rw [ ← Matrix.trace_transpose ] ; norm_num [ Matrix.mul_apply, mul_comm ] ;

/-
`dG` is nonnegative.
-/
lemma dG_nonneg (A B : Mat) : 0 ≤ dG A B := by
  exact mul_nonneg ( Real.sqrt_nonneg _ ) ( Real.arccos_nonneg _ )

/-! ### Orthogonal invariance of the Frobenius norm. -/

/-
Left multiplication by a rotation preserves the Frobenius norm.
-/
lemma frob_left_mul (A M : Mat) (hA : IsSO3 A) : frob (A * M) = frob M := by
  convert congr_arg Real.sqrt ?_ using 1;
  -- By the properties of the trace and the Frobenius norm, we have that the trace of $(A * M)^T * (A * M)$ is equal to the trace of $M^T * M$.
  have h_trace : Matrix.trace ((A * M)ᵀ * (A * M)) = Matrix.trace (Mᵀ * M) := by
    simp +decide [ ← Matrix.mul_assoc ];
    simp +decide [ Matrix.mul_assoc, hA.1 ];
  convert h_trace using 1 <;> simp +decide [ Matrix.trace, Matrix.mul_apply, sq ];
  · exact Finset.sum_comm.trans ( Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl );
  · exact Finset.sum_comm

/-
Right multiplication by a rotation preserves the Frobenius norm.
-/
lemma frob_right_mul (A M : Mat) (hA : IsSO3 A) : frob (M * A) = frob M := by
  unfold frob;
  -- Since $A$ is orthogonal, we have $A^T A = I$, and thus $(M * A) * (M * A)^T = M * (A * A^T) * M^T = M * M^T$.
  have h_ortho : (M * A) * (M * A).transpose = M * M.transpose := by
    simp_all +decide [ Matrix.mul_assoc, IsSO3 ];
    simp_all +decide [ ← Matrix.mul_assoc, mul_eq_one_comm.mp hA.1 ];
  -- The sum of the squares of the entries of a matrix is equal to the trace of the matrix multiplied by its transpose.
  have h_trace : ∀ (M : Mat), ∑ i, ∑ j, M i j ^ 2 = Matrix.trace (M * M.transpose) := by
    simp +decide [ Matrix.trace, Matrix.mul_apply, sq ];
  aesop

/-! ### Closure properties of `SO(3)`. -/

/-
`SO(3)` is closed under multiplication.
-/
lemma IsSO3_mul {A B : Mat} (hA : IsSO3 A) (hB : IsSO3 B) : IsSO3 (A * B) := by
  simp_all +decide [ IsSO3, Matrix.mul_assoc ];
  simp +decide [ ← Matrix.mul_assoc, hA.1, hB.1 ]

/-
`SO(3)` is closed under transpose.
-/
lemma IsSO3_transpose {A : Mat} (hA : IsSO3 A) : IsSO3 Aᵀ := by
  constructor <;> have := hA.1 <;> have := hA.2 <;> simp_all +decide [ mul_eq_one_comm ]

/-! ### The constructive geodesic. -/

/-
The exponential of a skew-symmetric matrix is a rotation.
-/
lemma exp_skew_isSO3 (X : Mat) (hX : Xᵀ = -X) : IsSO3 (NormedSpace.exp X) := by
  -- First, show that $E = \exp(X)$ satisfies $E^T E = 1$.
  have hE_transpose : (NormedSpace.exp X)ᵀ * NormedSpace.exp X = 1 := by
    -- By definition of exponentiation, we know that $(e^X)^T = e^{X^T}$.
    have h_exp_transpose : (NormedSpace.exp X)ᵀ = NormedSpace.exp Xᵀ := by
      grind +suggestions;
    rw [ h_exp_transpose, hX, ← Matrix.exp_add_of_commute ];
    · norm_num;
    · exact Commute.neg_left ( Commute.refl X );
  refine' ⟨ hE_transpose, _ ⟩;
  have h_det : ∃ Y : Mat, NormedSpace.exp X = Y * Y := by
    use NormedSpace.exp ( ( 1 / 2 : ℝ ) • X );
    rw [ ← Matrix.exp_add_of_commute ] <;> norm_num;
    rw [ ← add_smul ] ; norm_num;
  obtain ⟨ Y, hY ⟩ := h_det; have := congr_arg Matrix.det hE_transpose; norm_num [ hY, Matrix.det_mul ] at this ⊢;
  nlinarith

/-! ### The hat (skew) operator and Rodrigues' formula.

We build the axis–angle machinery: for a unit vector `v`, the skew matrix
`hat v` generates a one–parameter group of rotations about the axis `v`, and
`exp (θ • hat v)` has the closed form given by **Rodrigues' formula**
`1 + sin θ • hat v + (1 - cos θ) • (hat v)^2`.  This, together with the axis
extraction lemma `so3_rodrigues_decomp`, provides the matrix logarithm. -/

/-- The hat (cross–product) operator: `hat v` is the skew matrix with
`hat v * w = v × w`. -/
def hat (v : Fin 3 → ℝ) : Mat :=
  !![0, -v 2, v 1; v 2, 0, -v 0; -v 1, v 0, 0]

/-- `hat v` is skew–symmetric. -/
lemma hat_transpose (v : Fin 3 → ℝ) : (hat v)ᵀ = - hat v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hat]

/-- A scalar multiple of `hat v` is skew–symmetric. -/
lemma hat_skew_smul (θ : ℝ) (v : Fin 3 → ℝ) : (θ • hat v)ᵀ = -(θ • hat v) := by
  rw [Matrix.transpose_smul, hat_transpose]; simp

/-
The cube identity `(hat v)^3 = - hat v` for a unit vector `v`.
-/
lemma hat_cube (v : Fin 3 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    (hat v) ^ 3 = - hat v := by
  unfold hat;
  norm_num [ pow_succ, Matrix.mul_apply ];
  grind

/-- The Frobenius norm scales by the absolute value of the scalar. -/
lemma frob_smul (c : ℝ) (M : Mat) : frob (c • M) = |c| * frob M := by
  rw [frob_eq_norm, frob_eq_norm, norm_smul, Real.norm_eq_abs]

/-- The Frobenius norm of `hat v` for a unit vector `v` is `√2`. -/
lemma frob_hat (v : Fin 3 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    frob (hat v) = Real.sqrt 2 := by
  unfold frob
  have : (∑ i, ∑ j, (hat v i j) ^ 2) = 2 := by
    simp [hat, Fin.sum_univ_three]; nlinarith [hv]
  rw [this]

/-
**Rodrigues' formula.** For a unit vector `v` and any angle `t`,
`exp (t • hat v) = 1 + sin t • hat v + (1 - cos t) • (hat v)^2`.
-/
lemma rodrigues (v : Fin 3 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) (t : ℝ) :
    NormedSpace.exp (t • hat v)
      = 1 + Real.sin t • hat v + (1 - Real.cos t) • (hat v) ^ 2 := by
  -- Set `f := fun t => 1 + Real.sin t • hat v + (1 - Real.cos t) • (hat v)^2` and `h := fun t => NormedSpace.exp ((-t) • hat v) * f t`.
  set f : ℝ → Mat := fun t => 1 + Real.sin t • hat v + (1 - Real.cos t) • (hat v)^2
  set h : ℝ → Mat := fun t => NormedSpace.exp ((-t) • hat v) * f t;
  -- Show that `h` is differentiable and its derivative is zero.
  have h_deriv_zero : ∀ t, HasDerivAt h 0 t := by
    intro t;
    have h_deriv : HasDerivAt (fun t => NormedSpace.exp ((-t) • hat v)) (-NormedSpace.exp ((-t) • hat v) * hat v) t := by
      have h_deriv : HasDerivAt (fun t => NormedSpace.exp (t • (-hat v))) (NormedSpace.exp (t • (-hat v)) * (-hat v)) t := by
        convert hasDerivAt_exp_smul_const _ _ using 1;
        all_goals try exact ( inferInstance : CompleteSpace Mat );
      convert h_deriv using 1 <;> norm_num [ neg_smul ];
    have h_deriv_f : HasDerivAt f (Real.cos t • hat v + Real.sin t • (hat v)^2) t := by
      rw [ hasDerivAt_pi ];
      intro i;
      rw [ hasDerivAt_pi ];
      intro j; convert HasDerivAt.add ( HasDerivAt.add ( hasDerivAt_const _ _ ) ( HasDerivAt.smul ( Real.hasDerivAt_sin t ) ( hasDerivAt_const _ _ ) ) ) ( HasDerivAt.smul ( HasDerivAt.sub ( hasDerivAt_const _ _ ) ( Real.hasDerivAt_cos t ) ) ( hasDerivAt_const _ _ ) ) using 1 ; norm_num ; ring_nf;
      congr! 1;
      · norm_num [ Algebra.smul_def ];
      · infer_instance;
      · infer_instance;
      · infer_instance;
      · infer_instance;
    have h_deriv_h : HasDerivAt (fun t => NormedSpace.exp ((-t) • hat v) * f t) (NormedSpace.exp ((-t) • hat v) * (Real.cos t • hat v + Real.sin t • (hat v)^2) + (-NormedSpace.exp ((-t) • hat v) * hat v) * f t) t := by
      rw [ hasDerivAt_pi ] at *;
      intro i; simp_all +decide [ Matrix.mul_apply, hasDerivAt_pi ] ;
      intro j; convert HasDerivAt.sum fun k _ => HasDerivAt.mul ( h_deriv i k ) ( h_deriv_f k j ) using 1; simp +decide [ mul_comm ] ;
      any_goals exact Finset.univ;
      · exact funext fun x => by simp +decide [ mul_comm ] ;
      · simp +decide [ Finset.sum_add_distrib, add_comm ];
    convert h_deriv_h using 1;
    simp +zetaDelta at *;
    simp +decide [ mul_add, mul_assoc, pow_two ];
    rw [ show hat v * ( hat v * hat v ) = -hat v from ?_ ] ; ext i j ; norm_num ; ring;
    convert hat_cube v hv using 1;
    grobner;
  -- Since `h` is differentiable and its derivative is zero, `h` is constant.
  have h_const : ∀ t, h t = h 0 := by
    apply_rules [ is_const_of_deriv_eq_zero ];
    ext t; exact (by
    apply_rules [ is_const_of_deriv_eq_zero ];
    · exact fun t => ( h_deriv_zero t |> HasDerivAt.differentiableAt );
    · exact funext fun x => HasDerivAt.deriv ( h_deriv_zero x ));
  convert congr_arg ( fun x => ( NormedSpace.exp ( t • hat v ) ) * x ) ( h_const t ) using 1;
  · simp +zetaDelta at *;
    rw [ h_const t, mul_one ];
  · have h_exp : NormedSpace.exp (t • hat v) * NormedSpace.exp ((-t) • hat v) = 1 := by
      rw [ ← Matrix.exp_add_of_commute ] <;> norm_num [ mul_comm ];
    grind

/-- `rotAngle` is nonnegative (it is an `arccos`). -/
lemma rotAngle_nonneg (R : Mat) : 0 ≤ rotAngle R := Real.arccos_nonneg _

/-! #### Algebraic helpers for axis extraction. -/

/-- For `R ∈ SO(3)`, the squared norm of the axis vector
`(R₂₁-R₁₂, R₀₂-R₂₀, R₁₀-R₀₁)` equals `4 - (trace R - 1)² = 4 sin²θ`. -/
lemma so3_axis_norm_sq (R : Mat) (hR : IsSO3 R) :
    (R 2 1 - R 1 2) ^ 2 + (R 0 2 - R 2 0) ^ 2 + (R 1 0 - R 0 1) ^ 2
      = 4 - (Matrix.trace R - 1) ^ 2 := by
        simp_all +decide [ IsSO3, Matrix.det_fin_three ];
        simp_all +decide [ ← Matrix.ext_iff, Fin.forall_fin_succ, Matrix.mul_apply, trace ];
        norm_num [ Fin.sum_univ_three ] at *;
        grind

/-- `hat` is linear in its vector argument. -/
lemma hat_smul (c : ℝ) (v : Fin 3 → ℝ) : hat (c • v) = c • hat v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hat]

/-- The hat of the axis vector is the antisymmetric part `R - Rᵀ`. -/
lemma hat_axis_eq (R : Mat) :
    hat ![R 2 1 - R 1 2, R 0 2 - R 2 0, R 1 0 - R 0 1] = R - Rᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hat]

/-- The square of `hat v` is the outer product minus `‖v‖²`:
`(hat v)^2 = v vᵀ - ‖v‖² • 1`. -/
lemma hat_sq_eq (v : Fin 3 → ℝ) :
    (hat v) ^ 2
      = Matrix.of (fun i j => v i * v j) - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) • (1 : Mat) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hat, pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- For `R ∈ SO(3)`, `((trace R - 1)/2)² ≤ 1` (so the angle's cosine is valid). -/
lemma so3_trace_bound (R : Mat) (hR : IsSO3 R) : ((R.trace - 1) / 2) ^ 2 ≤ 1 := by
  have h := so3_axis_norm_sq R hR
  nlinarith [sq_nonneg (R 2 1 - R 1 2), sq_nonneg (R 0 2 - R 2 0),
    sq_nonneg (R 1 0 - R 0 1), h]

/-- The cosine of the rotation angle is `(trace R - 1)/2`. -/
lemma so3_cos_rotAngle (R : Mat) (hR : IsSO3 R) :
    Real.cos (rotAngle R) = (R.trace - 1) / 2 := by
  have hb := so3_trace_bound R hR
  rw [rotAngle, Real.cos_arccos] <;> nlinarith [hb]

/-- The sine of the rotation angle is `√(1 - ((trace R - 1)/2)²)`. -/
lemma so3_sin_rotAngle (R : Mat) :
    Real.sin (rotAngle R) = Real.sqrt (1 - ((R.trace - 1) / 2) ^ 2) := by
  rw [rotAngle, Real.sin_arccos]

/-
**The symmetric (Rodrigues) polynomial identity** for `R ∈ SO(3)`:
`(trace R + 1) • (R + Rᵀ - 2•1) = (hat a)^2` where `a` is the axis vector.
-/
lemma so3_sym_poly (R : Mat) (hR : IsSO3 R) :
    (R.trace + 1) • (R + Rᵀ - (2 : ℝ) • (1 : Mat))
      = (hat ![R 2 1 - R 1 2, R 0 2 - R 2 0, R 1 0 - R 0 1]) ^ 2 := by
  simp_all +decide [ IsSO3 ];
  simp_all +decide [ ← Matrix.ext_iff, Fin.forall_fin_succ, Matrix.mul_apply, Matrix.det_fin_three, Matrix.trace ];
  simp_all +decide [ Fin.sum_univ_three, Matrix.mul_apply, pow_two, hat ];
  grind

/-
A rotation with trace `3` is the identity (the `θ = 0` case).
-/
lemma so3_eq_one_of_trace_three (R : Mat) (hR : IsSO3 R) (htr : R.trace = 3) :
    R = 1 := by
  have h_trace : ∑ i, R i i ^ 2 + ∑ i, ∑ j ∈ Finset.univ.erase i, R i j ^ 2 = 3 := by
    have := congr_fun ( congr_fun hR.1 0 ) 0; ( have := congr_fun ( congr_fun hR.1 1 ) 1; ( have := congr_fun ( congr_fun hR.1 2 ) 2; ( norm_num [ Fin.sum_univ_three, Matrix.mul_apply ] at *; linarith!; ) ) );
  have h_diag : ∀ i, R i i = 1 := by
    have h_diag : ∑ i, (R i i - 1) ^ 2 + ∑ i, ∑ j ∈ Finset.univ.erase i, R i j ^ 2 = 0 := by
      simp_all +decide [ sub_sq, Finset.sum_add_distrib ];
      simp_all +decide [ ← Finset.mul_sum _ _ _, trace ] ; linarith;
    exact fun i => eq_of_sub_eq_zero ( by contrapose! h_diag; exact ne_of_gt ( add_pos_of_pos_of_nonneg ( lt_of_lt_of_le ( by positivity ) ( Finset.single_le_sum ( fun i _ => sq_nonneg ( R i i - 1 ) ) ( Finset.mem_univ i ) ) ) ( Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _ ) ) );
  simp_all +decide [ Fin.sum_univ_three ];
  ext i j; fin_cases i <;> fin_cases j <;> simp_all +decide <;> nlinarith! only [ h_trace ] ;

/-
**Rodrigues decomposition, generic case** (`0 < θ < π`, i.e. `sin θ ≠ 0`).
-/
lemma so3_rodrigues_decomp_generic (R : Mat) (hR : IsSO3 R)
    (hs : Real.sin (rotAngle R) ≠ 0) :
    ∃ v : Fin 3 → ℝ, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 ∧
      R = 1 + Real.sin (rotAngle R) • hat v
        + (1 - Real.cos (rotAngle R)) • (hat v) ^ 2 := by
  refine' ⟨ fun i => ( R 2 1 - R 1 2 ) / ( 2 * Real.sin ( rotAngle R ) ) * ( if i = 0 then 1 else 0 ) + ( R 0 2 - R 2 0 ) / ( 2 * Real.sin ( rotAngle R ) ) * ( if i = 1 then 1 else 0 ) + ( R 1 0 - R 0 1 ) / ( 2 * Real.sin ( rotAngle R ) ) * ( if i = 2 then 1 else 0 ), _, _ ⟩;
  · simp +decide;
    field_simp;
    rw [ so3_axis_norm_sq R hR, Real.sin_sq, so3_cos_rotAngle R hR ] ; ring;
  · -- By definition of $v$, we know that $hat v = \frac{1}{2 \sin \theta} (R - R^T)$.
    have h_hat_v : hat (fun i => (R 2 1 - R 1 2) / (2 * Real.sin (rotAngle R)) * (if i = 0 then 1 else 0) + (R 0 2 - R 2 0) / (2 * Real.sin (rotAngle R)) * (if i = 1 then 1 else 0) + (R 1 0 - R 0 1) / (2 * Real.sin (rotAngle R)) * (if i = 2 then 1 else 0)) = (1 / (2 * Real.sin (rotAngle R))) • (R - Rᵀ) := by
      ext i j; simp +decide [ hat, Matrix.transpose_apply ] ;
      fin_cases i <;> fin_cases j <;> norm_num <;> ring!;
    have h_hat_v_sq : (hat (fun i => (R 2 1 - R 1 2) / (2 * Real.sin (rotAngle R)) * (if i = 0 then 1 else 0) + (R 0 2 - R 2 0) / (2 * Real.sin (rotAngle R)) * (if i = 1 then 1 else 0) + (R 1 0 - R 0 1) / (2 * Real.sin (rotAngle R)) * (if i = 2 then 1 else 0))) ^ 2 = (1 / (4 * (Real.sin (rotAngle R)) ^ 2)) • ((R.trace + 1) • (R + Rᵀ - 2 • 1)) := by
      convert congr_arg ( fun x => x ^ 2 ) h_hat_v using 1;
      convert congr_arg ( fun x => ( 1 / ( 2 * Real.sin ( rotAngle R ) ) ) ^ 2 • x ) ( so3_sym_poly R hR ) using 1 <;> norm_num [ sq, mul_assoc, mul_left_comm, mul_comm ];
      · norm_num [ two_smul ] ; ring_nf;
      · rw [ hat_axis_eq ] ; ext i j ; norm_num ; ring_nf;
    simp_all +decide [ ← Matrix.ext_iff ];
    intro i j; rw [ show trace R = 1 + 2 * Real.cos ( rotAngle R ) by linarith [ so3_cos_rotAngle R hR ] ] ; ring_nf;
    rw [ Real.cos_sq' ] ; ring_nf;
    fin_cases i <;> fin_cases j <;> simp +decide [ hs ];
    all_goals erw [ show ( 2 : Matrix ( Fin 3 ) ( Fin 3 ) ℝ ) = fun i j => if i = j then 2 else 0 from by ext i j; fin_cases i <;> fin_cases j <;> rfl ] ; simp +decide ; ring;

/-
**Rodrigues decomposition, `θ = π` case** (`trace R = -1`).
-/
lemma so3_rodrigues_decomp_pi (R : Mat) (hR : IsSO3 R) (htr : R.trace = -1) :
    ∃ v : Fin 3 → ℝ, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 ∧
      R = 1 + Real.sin (rotAngle R) • hat v
        + (1 - Real.cos (rotAngle R)) • (hat v) ^ 2 := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, R k k + 1 > 0 := by
    contrapose! htr; simp_all +decide [ Fin.sum_univ_three, trace ] ;
    linarith [ htr 0, htr 1, htr 2 ];
  -- Let `v i := (R i k + (1:Mat) i k) / p` where `p := Real.sqrt (2 * (R k k + 1))`.
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → ℝ, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 ∧ ∀ i j, R i j + (1 : Mat) i j = 2 * v i * v j := by
    refine' ⟨ fun i => ( R i k + ( 1 : Mat ) i k ) / Real.sqrt ( 2 * ( R k k + 1 ) ), _, _ ⟩ <;> simp_all +decide [ Fin.forall_fin_succ, Matrix.one_apply ];
    · -- By definition of $v$, we know that $\sum_{i=0}^{2} v_i^2 = 1$.
      have hv_sum : (R 0 k + (if 0 = k then 1 else 0))^2 + (R 1 k + (if 1 = k then 1 else 0))^2 + (R 2 k + (if 2 = k then 1 else 0))^2 = 2 * (R k k + 1) := by
        fin_cases k <;> simp +decide at *;
        · have := congr_fun ( congr_fun hR.1 0 ) 0; norm_num [ Matrix.mul_apply, Fin.sum_univ_three ] at this; linarith!;
        · have := congr_fun ( congr_fun ( hR.1 ) 1 ) 1; norm_num [ Matrix.mul_apply, Fin.sum_univ_three ] at this; nlinarith!;
        · have := congr_fun ( congr_fun hR.1 2 ) 2; norm_num [ Fin.sum_univ_three, Matrix.mul_apply ] at this; nlinarith!;
      grind;
    · have h_symm : R 0 1 = R 1 0 ∧ R 0 2 = R 2 0 ∧ R 1 2 = R 2 1 := by
        have := so3_axis_norm_sq R hR; norm_num [ Fin.sum_univ_three, Matrix.trace ] at *; (
        exact ⟨ by nlinarith only [ this, htr ], by nlinarith only [ this, htr ], by nlinarith only [ this, htr ] ⟩);
      have h_eq : R 0 0 + R 1 1 + R 2 2 = -1 ∧ R 0 0 ^ 2 + R 0 1 ^ 2 + R 0 2 ^ 2 = 1 ∧ R 1 0 ^ 2 + R 1 1 ^ 2 + R 1 2 ^ 2 = 1 ∧ R 2 0 ^ 2 + R 2 1 ^ 2 + R 2 2 ^ 2 = 1 ∧ R 0 0 * R 1 0 + R 0 1 * R 1 1 + R 0 2 * R 1 2 = 0 ∧ R 0 0 * R 2 0 + R 0 1 * R 2 1 + R 0 2 * R 2 2 = 0 ∧ R 1 0 * R 2 0 + R 1 1 * R 2 1 + R 1 2 * R 2 2 = 0 := by
        have := hR.1; simp_all +decide [ ← Matrix.ext_iff, Fin.forall_fin_succ ] ;
        simp_all +decide [ Matrix.mul_apply, Fin.sum_univ_three ];
        exact ⟨ by linarith! [ htr, show trace R = R 0 0 + R 1 1 + R 2 2 from by rw [ trace ] ; simp +decide [ Fin.sum_univ_three ] ], by linarith, by linarith, by linarith ⟩;
      grind;
  -- Since `rotAngle R = π`, we have `Real.sin (rotAngle R) = 0` and `Real.cos (rotAngle R) = -1`.
  have h_sin_cos : Real.sin (rotAngle R) = 0 ∧ Real.cos (rotAngle R) = -1 := by
    unfold rotAngle; norm_num [ htr ] ;
  use v; simp_all +decide [ ← Matrix.ext_iff ] ;
  intro i j; rw [ hat_sq_eq ] ; simp +decide [ hv.1 ] ; ring_nf;
  linarith [ hv.2 i j ]

/-- **Axis extraction (the matrix logarithm of a rotation).** Every rotation
`R ∈ SO(3)` is a rotation by its angle `rotAngle R` about a unit axis `v`, i.e.
it satisfies Rodrigues' decomposition
`R = 1 + sin θ • hat v + (1 - cos θ) • (hat v)^2` with `θ = rotAngle R`.

This is the classical geometric fact that `exp : 𝔰𝔬(3) → SO(3)` is surjective;
proving it amounts to diagonalising `R` (extracting the rotation axis as the
eigenvector for eigenvalue `1`), with the angle `θ = π` (`sin θ = 0`) requiring
separate treatment. It is isolated here as the sole remaining obligation. -/
lemma so3_rodrigues_decomp (R : Mat) (hR : IsSO3 R) :
    ∃ v : Fin 3 → ℝ, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 ∧
      R = 1 + Real.sin (rotAngle R) • hat v
        + (1 - Real.cos (rotAngle R)) • (hat v) ^ 2 := by
  by_cases hs : Real.sin (rotAngle R) = 0
  · -- `sin θ = 0`, so `cos θ = ±1`.
    have hcos := so3_cos_rotAngle R hR
    have hpyth := Real.sin_sq_add_cos_sq (rotAngle R)
    have hcc : Real.cos (rotAngle R) = 1 ∨ Real.cos (rotAngle R) = -1 := by
      have h2 : Real.cos (rotAngle R) ^ 2 = 1 := by rw [hs] at hpyth; nlinarith [hpyth]
      have hfac : (Real.cos (rotAngle R) - 1) * (Real.cos (rotAngle R) + 1) = 0 := by
        nlinarith [h2]
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hcc with h1 | h1
    · -- `cos θ = 1`, `trace R = 3`, `R = 1`.
      have htr : R.trace = 3 := by rw [h1] at hcos; linarith
      refine ⟨![1, 0, 0], by simp, ?_⟩
      rw [hs, h1]; simp [so3_eq_one_of_trace_three R hR htr]
    · -- `cos θ = -1`, `trace R = -1`.
      have htr : R.trace = -1 := by rw [h1] at hcos; linarith
      exact so3_rodrigues_decomp_pi R hR htr
  · exact so3_rodrigues_decomp_generic R hR hs

/-- **Existence of the matrix logarithm of a rotation.** For `R ∈ SO(3)` there
is a skew-symmetric `X` with `exp X = R` and Frobenius norm `√2 · rotAngle R`
(i.e. `‖log R‖_F = √2 · θ`). -/
lemma exists_skew_log (R : Mat) (hR : IsSO3 R) :
    ∃ X : Mat, Xᵀ = -X ∧ NormedSpace.exp X = R ∧ frob X = Real.sqrt 2 * rotAngle R := by
  obtain ⟨v, hv, hRdec⟩ := so3_rodrigues_decomp R hR
  refine ⟨rotAngle R • hat v, hat_skew_smul _ _, ?_, ?_⟩
  · rw [rodrigues v hv (rotAngle R), ← hRdec]
  · rw [frob_smul, frob_hat v hv, abs_of_nonneg (rotAngle_nonneg R), mul_comm]

/-- The geodesic curve from `A` with initial velocity direction `X`. -/
noncomputable def geoPath (A X : Mat) : ℝ → Mat := fun t => A * NormedSpace.exp (t • X)

@[simp] lemma geoPath_apply_zero (A X : Mat) : geoPath A X 0 = A := by
  simp [geoPath]

lemma geoPath_apply_one (A X : Mat) : geoPath A X 1 = A * NormedSpace.exp X := by
  simp [geoPath]

/-- The derivative of the geodesic curve. -/
lemma geoPath_hasDerivAt (A X : Mat) (t : ℝ) :
    HasDerivAt (geoPath A X) (A * (NormedSpace.exp (t • X) * X)) t :=
  (hasDerivAt_exp_smul_const (𝕂 := ℝ) X t).const_mul A

lemma geoPath_contDiffOn (A X : Mat) : ContDiffOn ℝ 1 (geoPath A X) (Set.Icc (0:ℝ) 1) := by
  apply ContDiff.contDiffOn
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (geoPath_hasDerivAt A X t).differentiableAt, ?_⟩
  have hderiv : deriv (geoPath A X) = fun t => A * (NormedSpace.exp (t • X) * X) := by
    funext t; exact (geoPath_hasDerivAt A X t).deriv
  rw [hderiv]
  have hc : Continuous (fun t : ℝ => NormedSpace.exp (t • X)) := by
    have : Continuous (fun t : ℝ => t • X) := by fun_prop
    exact (NormedSpace.exp_continuous).comp this
  fun_prop

lemma geoPath_isSO3 (A X : Mat) (hA : IsSO3 A) (hX : Xᵀ = -X) (t : ℝ) :
    IsSO3 (geoPath A X t) := by
      convert IsSO3_mul hA ( exp_skew_isSO3 ( t • X ) ?_ ) using 1;
      simp +decide [ hX, Matrix.transpose_smul ]

/-
The length of the geodesic curve equals `frob X`.
-/
lemma geoPath_pathLen (A X : Mat) (hA : IsSO3 A) (hX : Xᵀ = -X) :
    pathLen (geoPath A X) = frob X := by
      -- By definition of path length, we have:
      unfold pathLen;
      rw [ intervalIntegral.integral_congr fun t ht => ?_ ];
      rotate_left;
      use fun t => frob ( A * ( NormedSpace.exp ( t • X ) * X ) );
      · rw [ deriv ];
        rw [ show fderiv ℝ ( geoPath A X ) t = ( ContinuousLinearMap.smulRight ( 1 : ℝ →L[ℝ] ℝ ) ( A * ( NormedSpace.exp ( t • X ) * X ) ) ) from ?_ ] ; aesop;
        exact HasFDerivAt.fderiv ( geoPath_hasDerivAt A X t |> HasDerivAt.hasFDerivAt );
      · rw [ intervalIntegral.integral_congr fun t ht => ?_ ];
        rotate_left;
        use fun t => frob X;
        · convert frob_left_mul A _ hA using 1;
          convert frob_left_mul ( NormedSpace.exp ( t • X ) ) X ( exp_skew_isSO3 ( t • X ) ?_ ) |> Eq.symm using 1;
          simp +decide [ hX, Matrix.transpose_smul ];
        · norm_num

/-! ### The key algebraic estimate for optimality. -/

/-
**Key estimate.** For `R ∈ SO(3)` with angle `θ` (so `cos θ = (trace R-1)/2`)
and a skew matrix `S`, one has `|trace (R * S)| ≤ √2 · sin θ · ‖S‖_F`, written here
with `sin θ = √(1 - ((trace R - 1)/2)²)`.
-/
lemma trace_mul_skew_le (R S : Mat) (hR : IsSO3 R) (hS : Sᵀ = -S) :
    |Matrix.trace (R * S)|
      ≤ Real.sqrt 2 * Real.sqrt (1 - ((Matrix.trace R - 1) / 2) ^ 2) * frob S := by
        -- By definition of $a$, we know that $a_0 = R_{21} - R_{12}$, $a_1 = R_{02} - R_{20}$, and $a_2 = R_{10} - R_{01}$.
        set a0 := R 2 1 - R 1 2
        set a1 := R 0 2 - R 2 0
        set a2 := R 1 0 - R 0 1
        have ha : a0^2 + a1^2 + a2^2 = 4 - (Matrix.trace R - 1)^2 := by
          convert so3_axis_norm_sq R hR using 1;
        -- By definition of $s$, we know that $s_0 = S_{12}$, $s_1 = S_{20}$, and $s_2 = S_{01}$.
        set s0 := S 1 2
        set s1 := S 2 0
        set s2 := S 0 1
        have hs : |(R * S).trace| = |s0 * a0 + s1 * a1 + s2 * a2| := by
          simp_all +decide [ Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three ];
          rw [ ← Matrix.ext_iff ] at hS;
          simp +zetaDelta at *;
          grind;
        -- By definition of $frob$, we know that $frob S = \sqrt{2(s0^2 + s1^2 + s2^2)}$.
        have hfrob : frob S = Real.sqrt (2 * (s0^2 + s1^2 + s2^2)) := by
          unfold frob; norm_num [ Fin.sum_univ_three ];
          rw [ ← Real.sqrt_mul <| by positivity ] ; congr 1 ; norm_num [ ← Matrix.ext_iff ] at *;
          grind +revert;
        rw [ hs, hfrob, ← Real.sqrt_mul <| by positivity ];
        rw [ ← Real.sqrt_mul <| by nlinarith ] ; exact Real.abs_le_sqrt <| by nlinarith [ sq_nonneg ( s0 * a1 - s1 * a0 ), sq_nonneg ( s0 * a2 - s2 * a0 ), sq_nonneg ( s1 * a2 - s2 * a1 ) ] ;

/-! ### Optimality: differentiation and comparison machinery. -/

/-- Transpose commutes with `HasDerivAt`. -/
lemma hasDerivAt_transpose {g : ℝ → Mat} {g' : Mat} {t : ℝ}
    (h : HasDerivAt g g' t) : HasDerivAt (fun s => (g s)ᵀ) (g'ᵀ) t := by
  let L := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have := L.hasFDerivAt.comp_hasDerivAt t h
  simpa [L] using this

/-
An admissible path is differentiable at interior points, with two-sided
derivative `deriv γ t`.
-/
lemma admissible_hasDerivAt {γ : ℝ → Mat}
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt γ (deriv γ t) t := by
      have h_diff : DifferentiableOn ℝ γ (Set.Ioo 0 1) := by
        intro t ht;
        have h_diff : DifferentiableOn ℝ γ (Set.Icc 0 1) := by
          intro x hx;
          have := hγ x hx;
          convert this.differentiableWithinAt _;
          norm_num;
        convert h_diff t ( Set.Ioo_subset_Icc_self ht ) |> DifferentiableWithinAt.mono <| Set.Ioo_subset_Icc_self using 1;
      convert h_diff.hasFDerivAt ( Ioo_mem_nhds ht.1 ht.2 ) |> HasFDerivAt.hasDerivAt using 1

/-
Body velocity `S t = (γ t)ᵀ * γ' t` is skew.
-/
lemma body_velocity_skew {γ : ℝ → Mat}
    (hsmooth : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt γ (deriv γ t) t)
    (hso3 : ∀ t ∈ Set.Icc (0:ℝ) 1, IsSO3 (γ t))
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ((γ t)ᵀ * deriv γ t)ᵀ = -((γ t)ᵀ * deriv γ t) := by
      have h_prod_rule : HasDerivAt (fun s => (γ s)ᵀ * γ s) ((deriv γ t)ᵀ * γ t + (γ t)ᵀ * deriv γ t) t := by
        have := hsmooth t ht;
        rw [ hasDerivAt_pi ] at *;
        simp_all +decide [ Fin.sum_univ_three, Matrix.mul_apply, hasDerivAt_pi ];
        intro i j; convert HasDerivAt.add ( HasDerivAt.add ( HasDerivAt.mul ( this 0 i ) ( this 0 j ) ) ( HasDerivAt.mul ( this 1 i ) ( this 1 j ) ) ) ( HasDerivAt.mul ( this 2 i ) ( this 2 j ) ) using 1 ; ring;
      have h_const : HasDerivAt (fun s => (γ s)ᵀ * γ s) 0 t := by
        have h_const : ∀ᶠ s in nhds t, (γ s)ᵀ * γ s = 1 := by
          exact Filter.eventually_of_mem ( Ioo_mem_nhds ht.1 ht.2 ) fun s hs => hso3 s ( Set.Ioo_subset_Icc_self hs ) |>.1;
        rw [ hasDerivAt_pi ];
        exact fun i => HasDerivAt.congr_of_eventuallyEq ( hasDerivAt_const _ _ ) ( by filter_upwards [ h_const ] with x hx; aesop );
      rw [ hasDerivAt_pi ] at *;
      simp_all +decide [ hasDerivAt_iff_tendsto_slope_zero ];
      exact eq_neg_of_add_eq_zero_left ( tendsto_nhds_unique ( tendsto_pi_nhds.mpr h_prod_rule ) ( tendsto_pi_nhds.mpr h_const ) )

/-
Reconstruct the velocity: `γ t * S t = γ' t`.
-/
lemma deriv_eq_mul_body {γ : ℝ → Mat}
    (hso3 : ∀ t ∈ Set.Icc (0:ℝ) 1, IsSO3 (γ t))
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    γ t * ((γ t)ᵀ * deriv γ t) = deriv γ t := by
      rw [ ← Matrix.mul_assoc, mul_eq_one_comm.mp ( hso3 t ( Set.Ioo_subset_Icc_self ht ) |>.1 ), Matrix.one_mul ]

/-- The cosine function `c t = (trace(Aᵀ γ t) - 1)/2` is `C¹`. -/
lemma cfun_contDiffOn (A : Mat) {γ : ℝ → Mat}
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1)) :
    ContDiffOn ℝ 1 (fun s => (Matrix.trace (Aᵀ * γ s) - 1)/2) (Set.Icc 0 1) := by
  let Lmul : Mat →L[ℝ] Mat := (ContinuousLinearMap.mul ℝ Mat) Aᵀ
  let Ltr : Mat →L[ℝ] ℝ := (Matrix.traceLinearMap (Fin 3) ℝ ℝ).toContinuousLinearMap
  have hL : ContDiffOn ℝ 1 (fun s => Matrix.trace (Aᵀ * γ s)) (Set.Icc 0 1) := by
    have : ContDiffOn ℝ 1 (fun s => Ltr (Lmul (γ s))) (Set.Icc 0 1) :=
      (Ltr.comp Lmul).contDiff.comp_contDiffOn hγ
    simpa [Ltr, Lmul, Matrix.traceLinearMap] using this
  exact (hL.sub contDiffOn_const).div_const 2

/-- Derivative of `c t = (trace(Aᵀ γ t) - 1)/2`. -/
lemma cfun_hasDerivAt (A : Mat) {γ : ℝ → Mat}
    (hsmooth : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt γ (deriv γ t) t)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => (Matrix.trace (Aᵀ * γ s) - 1)/2)
      (Matrix.trace (Aᵀ * deriv γ t)/2) t := by
  have h1 : HasDerivAt (fun s => Aᵀ * γ s) (Aᵀ * deriv γ t) t := (hsmooth t ht).const_mul Aᵀ
  let L := (Matrix.traceLinearMap (Fin 3) ℝ ℝ).toContinuousLinearMap
  have h2 : HasDerivAt (fun s => Matrix.trace (Aᵀ * γ s)) (Matrix.trace (Aᵀ * deriv γ t)) t := by
    have := L.hasFDerivAt.comp_hasDerivAt t h1
    simpa [L, Matrix.traceLinearMap] using this
  have h3 := (h2.sub_const 1).div_const 2
  simpa using h3

/-- `v t = (1/√2) · frob (γ' t)` is interval integrable on `[0,1]`. -/
lemma vfun_intervalIntegrable {γ : ℝ → Mat}
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1)) :
    IntervalIntegrable (fun s => (1/Real.sqrt 2) * frob (deriv γ s))
      MeasureTheory.volume 0 1 := by
  have hfrob : Continuous frob := continuous_norm.congr (fun M => (frob_eq_norm M).symm)
  have hd : ContinuousOn (derivWithin γ (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hγ.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) le_rfl
  have hcont : ContinuousOn (fun s => frob (derivWithin γ (Set.Icc 0 1) s)) (Set.Icc 0 1) :=
    hfrob.comp_continuousOn hd
  have hg_int : IntervalIntegrable (fun s => frob (derivWithin γ (Set.Icc 0 1) s)) volume 0 1 :=
    hcont.intervalIntegrable_of_Icc (by norm_num)
  have hmem : Set.Ioo (0:ℝ) 1 ∈ ae (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
    rw [mem_ae_iff, Measure.restrict_apply' measurableSet_Ioc]
    refine measure_mono_null ?_ (show volume ({1} : Set ℝ) = 0 by simp)
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioo, Set.mem_Ioc,
      Set.mem_singleton_iff] at *
    rcases hx with ⟨hno, h1, h2⟩
    rcases lt_or_eq_of_le h2 with h | h
    · exact absurd ⟨h1, h⟩ hno
    · exact h
  have key : IntervalIntegrable (fun s => frob (deriv γ s)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hg_int ⊢
    refine hg_int.congr ?_
    filter_upwards [hmem] with s hs
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
  exact key.const_mul _

/-
**Step 1 — the angular speed bound** `|c'(t)| ≤ √(1 - c(t)²) · v(t)`.
-/
lemma path_speed_bound (A : Mat) (hA : IsSO3 A) {γ : ℝ → Mat}
    (hsmooth : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt γ (deriv γ t) t)
    (hso3 : ∀ t ∈ Set.Icc (0:ℝ) 1, IsSO3 (γ t))
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    |deriv (fun s => (Matrix.trace (Aᵀ * γ s) - 1)/2) t|
      ≤ Real.sqrt (1 - ((Matrix.trace (Aᵀ * γ t) - 1)/2)^2)
          * ((1/Real.sqrt 2) * frob (deriv γ t)) := by
            -- Using the key estimate, we have `|Matrix.trace (R * S)| ≤ Real.sqrt 2 * Real.sqrt (1 - c(t)^2) * frob S`.
            have h_key_estimate : |Matrix.trace (Aᵀ * deriv γ t)| ≤ Real.sqrt 2 * Real.sqrt (1 - ((Matrix.trace (Aᵀ * γ t) - 1) / 2) ^ 2) * frob ((γ t)ᵀ * deriv γ t) := by
              convert trace_mul_skew_le ( Aᵀ * γ t ) ( ( γ t ) ᵀ * deriv γ t ) ( IsSO3_mul ( IsSO3_transpose hA ) ( hso3 t <| Set.Ioo_subset_Icc_self ht ) ) ( body_velocity_skew hsmooth hso3 ht ) using 1;
              rw [ ← deriv_eq_mul_body hso3 ht ];
              simp +decide [ ← Matrix.mul_assoc, hso3 t ( Set.Ioo_subset_Icc_self ht ) |>.1 ];
            -- Using the fact that `frob (deriv γ t) = frob ((γ t)ᵀ * deriv γ t)`, we can simplify the right-hand side.
            have h_frob_eq : frob (deriv γ t) = frob ((γ t)ᵀ * deriv γ t) := by
              convert frob_left_mul ( γ t )ᵀ ( deriv γ t ) ( hso3 t ( Set.Ioo_subset_Icc_self ht ) |> IsSO3_transpose ) |> Eq.symm using 1;
            rw [ h_frob_eq, cfun_hasDerivAt A hsmooth ht |> HasDerivAt.deriv ];
            convert div_le_div_of_nonneg_right h_key_estimate zero_le_two using 1 ; ring_nf;
            · norm_num [ abs_mul, abs_of_nonneg ];
            · grind

/-- A `C¹` real function on `[0,1]` is differentiable (with two-sided derivative
`deriv f s`) at interior points. -/
lemma contDiffOn_hasDerivAt_interior {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt f (deriv f s) s := by
  have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 1) := by
    intro x hx
    exact ((hf x (Set.Ioo_subset_Icc_self hx)).differentiableWithinAt (by norm_num)).mono
      Set.Ioo_subset_Icc_self
  exact ((hdiff s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt

/-
**Step 2 — fixed regularization** `Φ_a(t) = arccos (a · c t)` for `a ∈ [0,1)`.
-/
lemma arccos_mul_le_aux {c v : ℝ → ℝ}
    (hc : ContDiffOn ℝ 1 c (Set.Icc 0 1))
    (hc01 : ∀ t ∈ Set.Icc (0:ℝ) 1, |c t| ≤ 1)
    (hc0 : c 0 = 1)
    (hv_int : IntervalIntegrable v MeasureTheory.volume 0 1)
    (hv_nonneg : ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 ≤ v t)
    (hbound : ∀ t ∈ Set.Ioo (0:ℝ) 1, |deriv c t| ≤ Real.sqrt (1 - (c t)^2) * v t)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Real.arccos (a * c 1) ≤ Real.arccos a + ∫ t in (0:ℝ)..1, v t := by
      -- Set Φ(t) = arccos (a * c t).
      set Φ : ℝ → ℝ := fun t => Real.arccos (a * c t);
      -- Show that Φ' is integrable over [0,1].
      have h_integrable : IntervalIntegrable (fun t => -(1 / Real.sqrt (1 - (a * c t)^2)) * (a * deriv c t)) volume 0 1 := by
        have h_cont : ContinuousOn (fun t => -(1 / Real.sqrt (1 - (a * c t)^2)) * (a * derivWithin c (Set.Icc 0 1) t)) (Set.Icc 0 1) := by
          refine' ContinuousOn.mul _ _;
          · refine' ContinuousOn.neg ( ContinuousOn.div continuousOn_const _ _ );
            · exact ContinuousOn.sqrt ( continuousOn_const.sub ( ContinuousOn.pow ( continuousOn_const.mul ( hc.continuousOn ) ) 2 ) );
            · exact fun t ht => ne_of_gt <| Real.sqrt_pos.mpr <| by nlinarith [ show a ^ 2 < 1 by nlinarith, show c t ^ 2 ≤ 1 by nlinarith [ abs_le.mp <| hc01 t ht ] ] ;
          · refine' ContinuousOn.mul continuousOn_const _;
            have := hc.continuousOn_derivWithin;
            exact this ( uniqueDiffOn_Icc ( by norm_num ) ) le_rfl;
        rw [ intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one ] at *;
        exact ( h_cont.integrableOn_Icc.mono_set <| Set.Ioo_subset_Icc_self ) |> fun h => h.congr_fun ( fun x hx => by rw [ derivWithin_of_mem_nhds ( Icc_mem_nhds hx.1 hx.2 ) ] ) measurableSet_Ioo;
      -- Show that |Φ'(t)| ≤ v(t) on (0,1).
      have h_bound : ∀ t ∈ Set.Ioo 0 1, |-(1 / Real.sqrt (1 - (a * c t)^2)) * (a * deriv c t)| ≤ v t := by
        intro t ht; specialize hbound t ht; simp_all +decide [ abs_mul, abs_neg, abs_of_nonneg, Real.sqrt_nonneg ] ;
        rw [ inv_mul_le_iff₀ ( Real.sqrt_pos.mpr <| by nlinarith [ show a ^ 2 < 1 by nlinarith, show c t ^ 2 ≤ 1 by nlinarith [ abs_le.mp ( hc01 t ht.1.le ht.2.le ) ] ] ) ];
        refine' le_trans ( mul_le_mul_of_nonneg_left hbound ha0 ) _;
        rw [ ← mul_assoc ];
        exact mul_le_mul_of_nonneg_right ( Real.le_sqrt_of_sq_le ( by nlinarith [ show a ^ 2 ≤ 1 by nlinarith, show c t ^ 2 ≤ 1 by nlinarith [ abs_le.mp ( hc01 t ht.1.le ht.2.le ) ], Real.mul_self_sqrt ( show 0 ≤ 1 - c t ^ 2 by nlinarith [ abs_le.mp ( hc01 t ht.1.le ht.2.le ) ] ) ] ) ) ( hv_nonneg t ht.1 ht.2 );
      -- Apply the Fundamental Theorem of Calculus to Φ.
      have h_ftc : ∫ t in (0:ℝ)..1, -(1 / Real.sqrt (1 - (a * c t)^2)) * (a * deriv c t) = Φ 1 - Φ 0 := by
        rw [ intervalIntegral.integral_eq_sub_of_hasDeriv_right ];
        · exact Real.continuous_arccos.comp_continuousOn ( continuousOn_const.mul ( hc.continuousOn.mono ( by norm_num [ Set.Icc_subset_Icc ] ) ) );
        · intro t ht; convert HasDerivAt.hasDerivWithinAt ( HasDerivAt.comp t ( Real.hasDerivAt_arccos .. ) ( HasDerivAt.const_mul a <| contDiffOn_hasDerivAt_interior hc <| by aesop ) ) using 1 ; ring_nf;
          · norm_num at ht ; nlinarith [ abs_le.mp ( hc01 t <| by constructor <;> linarith ) ];
          · norm_num at ht ; nlinarith [ abs_le.mp ( hc01 t <| by constructor <;> linarith ) ];
        · exact h_integrable;
      -- Apply the bound to the integral.
      have h_integral_bound : ∫ t in (0:ℝ)..1, |-(1 / Real.sqrt (1 - (a * c t)^2)) * (a * deriv c t)| ≤ ∫ t in (0:ℝ)..1, v t := by
        rw [ intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one ];
        rw [ MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo ];
        refine' MeasureTheory.integral_mono_of_nonneg _ _ _;
        · exact Filter.Eventually.of_forall fun t => abs_nonneg _;
        · exact hv_int.1.mono_set <| Set.Ioo_subset_Ioc_self;
        · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioo ] with t ht using h_bound t ht;
      have h_integral_bound : |∫ t in (0:ℝ)..1, -(1 / Real.sqrt (1 - (a * c t)^2)) * (a * deriv c t)| ≤ ∫ t in (0:ℝ)..1, v t := by
        refine' le_trans ( by apply_rules [ intervalIntegral.abs_integral_le_integral_abs ] ; norm_num ) h_integral_bound;
      grind

/-
**Step 2 — comparison lemma.** If `c ∈ C¹([0,1])` with `c 0 = 1` and
`|c t| ≤ 1`, `v ≥ 0`, and `|c'(t)| ≤ √(1 - c(t)²) · v(t)`, then
`arccos (c 1) ≤ ∫₀¹ v`.
-/
lemma arccos_le_integral_of_speed_bound {c v : ℝ → ℝ}
    (hc : ContDiffOn ℝ 1 c (Set.Icc 0 1))
    (hc01 : ∀ t ∈ Set.Icc (0:ℝ) 1, |c t| ≤ 1)
    (hc0 : c 0 = 1)
    (hv_int : IntervalIntegrable v MeasureTheory.volume 0 1)
    (hv_nonneg : ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 ≤ v t)
    (hbound : ∀ t ∈ Set.Ioo (0:ℝ) 1, |deriv c t| ≤ Real.sqrt (1 - (c t)^2) * v t) :
    Real.arccos (c 1) ≤ ∫ t in (0:ℝ)..1, v t := by
      have h_aux : ∀ a : ℝ, 0 ≤ a → a < 1 → Real.arccos (a * c 1) ≤ Real.arccos a + ∫ t in (0 : ℝ)..1, v t := by
        intros a ha ha_lt_one
        apply arccos_mul_le_aux hc hc01 hc0 hv_int hv_nonneg hbound ha ha_lt_one;
      -- By taking the limit as $a$ approaches $1$ from the left, we can conclude the proof.
      have h_lim : Filter.Tendsto (fun a : ℝ => Real.arccos (a * c 1)) (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.arccos (c 1))) := by
        exact tendsto_nhdsWithin_of_tendsto_nhds ( Continuous.tendsto' ( Real.continuous_arccos.comp <| by continuity ) _ _ <| by norm_num );
      have h_lim : Filter.Tendsto (fun a : ℝ => Real.arccos a + ∫ t in (0 : ℝ)..1, v t) (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.arccos 1 + ∫ t in (0 : ℝ)..1, v t)) := by
        exact Filter.Tendsto.add ( Real.continuous_arccos.continuousWithinAt ) tendsto_const_nhds;
      simpa using le_of_tendsto_of_tendsto ‹Filter.Tendsto ( fun a : ℝ => arccos ( a * c 1 ) ) ( nhdsWithin 1 ( Set.Iio 1 ) ) ( nhds ( arccos ( c 1 ) ) ) › h_lim ( Filter.eventually_of_mem ( Ioo_mem_nhdsLT zero_lt_one ) fun x hx => h_aux x hx.1.le hx.2 )

/-! ### The two halves of the main theorem. -/

/-- **Lower bound (optimality).** Every admissible path from `A` to `B` has
length at least `dG A B`. This is the statement that no path beats the
geodesic. -/
lemma dG_le_pathLen (A B : Mat) (hA : IsSO3 A)
    (γ : ℝ → Mat) (hγ : Admissible A B γ) : dG A B ≤ pathLen γ := by
  obtain ⟨hso3, hcd, h0, h1⟩ := hγ
  set c : ℝ → ℝ := fun s => (Matrix.trace (Aᵀ * γ s) - 1)/2 with hc_def
  set v : ℝ → ℝ := fun s => (1/Real.sqrt 2) * frob (deriv γ s) with hv_def
  have hsmooth : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt γ (deriv γ t) t :=
    fun t ht => admissible_hasDerivAt hcd ht
  have hc : ContDiffOn ℝ 1 c (Set.Icc 0 1) := cfun_contDiffOn A hcd
  have hc01 : ∀ t ∈ Set.Icc (0:ℝ) 1, |c t| ≤ 1 := by
    intro t ht
    have hR : IsSO3 (Aᵀ * γ t) := IsSO3_mul (IsSO3_transpose hA) (hso3 t ht)
    have hb := so3_trace_bound (Aᵀ * γ t) hR
    have hsq : (c t)^2 ≤ 1 := by simpa [hc_def] using hb
    nlinarith [abs_nonneg (c t), sq_abs (c t), hsq]
  have hc0 : c 0 = 1 := by
    simp only [hc_def, h0]
    rw [show Aᵀ * A = 1 from hA.1]
    simp [Matrix.trace_one]
    norm_num
  have hv_int : IntervalIntegrable v MeasureTheory.volume 0 1 := vfun_intervalIntegrable hcd
  have hv_nonneg : ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 ≤ v t := by
    intro t _
    exact mul_nonneg (by positivity) (frob_nonneg _)
  have hbound : ∀ t ∈ Set.Ioo (0:ℝ) 1, |deriv c t| ≤ Real.sqrt (1 - (c t)^2) * v t := by
    intro t ht
    have := path_speed_bound A hA hsmooth hso3 ht
    simpa [hc_def, hv_def] using this
  have hcomp := arccos_le_integral_of_speed_bound hc hc01 hc0 hv_int hv_nonneg hbound
  have hc1 : c 1 = (Matrix.trace (Aᵀ * B) - 1)/2 := by simp [hc_def, h1]
  have hint : (∫ t in (0:ℝ)..1, v t) = (1/Real.sqrt 2) * pathLen γ := by
    simp only [hv_def, pathLen]
    rw [intervalIntegral.integral_const_mul]
  rw [hc1, hint] at hcomp
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  calc dG A B = Real.sqrt 2 * Real.arccos ((Matrix.trace (Aᵀ * B) - 1)/2) := rfl
    _ ≤ Real.sqrt 2 * ((1/Real.sqrt 2) * pathLen γ) :=
        mul_le_mul_of_nonneg_left hcomp (Real.sqrt_nonneg 2)
    _ = pathLen γ := by field_simp

/-- **Upper bound (achievability).** The geodesic path realises the distance:
`dG A B` is the length of an admissible path. -/
lemma dG_mem_lengthSet (A B : Mat) (hA : IsSO3 A) (hB : IsSO3 B) :
    dG A B ∈ lengthSet A B := by
  have hAB : IsSO3 (Aᵀ * B) := IsSO3_mul (IsSO3_transpose hA) hB
  obtain ⟨X, hXskew, hXexp, hXnorm⟩ := exists_skew_log (Aᵀ * B) hAB
  refine ⟨geoPath A X, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t _; exact geoPath_isSO3 A X hA hXskew t
  · exact geoPath_contDiffOn A X
  · exact geoPath_apply_zero A X
  · rw [geoPath_apply_one, hXexp, ← Matrix.mul_assoc, mul_eq_one_comm.mp hA.1,
      Matrix.one_mul]
  · rw [geoPath_pathLen A X hA hXskew, hXnorm]; rfl

/-! ### Main theorem. -/

/-- `dG A B` is a lower bound for the set of admissible path lengths. -/
lemma dG_lowerBound (A B : Mat) (hA : IsSO3 A) :
    ∀ L ∈ lengthSet A B, dG A B ≤ L := by
  rintro L ⟨γ, hγ, rfl⟩
  exact dG_le_pathLen A B hA γ hγ

/-- **Geodesic distance on `SO(3)`.** For rotation matrices `A, B`, the formula
`d_g(A,B) = ‖log(Aᵀ B)‖_F` (here `dG A B`) equals the length of the shortest
path between `A` and `B` within `SO(3)`. -/
theorem geoDist_eq (A B : Mat) (hA : IsSO3 A) (hB : IsSO3 B) :
    geoDist A B = dG A B := by
  have hmem : dG A B ∈ lengthSet A B := dG_mem_lengthSet A B hA hB
  have hlb : ∀ L ∈ lengthSet A B, dG A B ≤ L := dG_lowerBound A B hA
  have hbdd : BddBelow (lengthSet A B) := ⟨dG A B, hlb⟩
  refine le_antisymm ?_ ?_
  · exact csInf_le hbdd hmem
  · exact le_csInf ⟨dG A B, hmem⟩ hlb

end SO3Geodesic