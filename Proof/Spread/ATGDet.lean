module

public import Spread.ATGProject
public import Spread.ATGLattice
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Star.Real

/-! Compare the dyadic lower bound with a tangent to the log-determinant
on the Gram matrix. The tangent at the squared singular value four
avoids the loss for large relative errors in the rank-only estimate. -/
@[expose] public section
noncomputable section
namespace Spread.ATG
open Matrix Finset Real
open scoped Matrix
variable {I J : Type} [Fintype I] [Fintype J]

lemma log_lower [DecidableEq I] (b q : ℕ) (Z G : Matrix I I ℤ)
    (h : (approx b q Z G).det ≠ 0) :
    q * (Fintype.card I:ℝ) * log 2 ≤
      (q+(b:ℝ)) * (cast Z).rank * log 2 + log |(approx b q Z G).det| := by
  have e := log_le_log (by positivity) (norm_lower b q Z G h)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (abs_ne_zero.mpr h),
    log_pow,log_pow,log_pow,log_pow,log_pow,log_pow] at e
  push_cast at e
  linarith only [e]

lemma tangent {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    log x ≤ 2*log c + x/(c^2) - 1 := by
  have e := log_le_sub_one_of_pos (div_pos hx (pow_pos hc 2))
  rw [log_div hx.ne' (pow_pos hc 2).ne',log_pow] at e
  push_cast at e
  linarith only [e]

lemma log_upper [DecidableEq I] (M : Matrix I I ℝ)
    (h : M.det ≠ 0) {c : ℝ} (hc : 0 < c) :
    2 * log |M.det| ≤ Fintype.card I * (2*log c - 1) + energy M / c^2 := by
  have g : (Mᵀ * M).PosSemidef := by
    rw [←conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self _
  let x := g.isHermitian.eigenvalues
  have p : |M.det|^2 = ∏ i, x i := by
    rw [sq_abs,sq,←det_transpose M] -- the determinant of the transpose is unchanged
    simpa only [Matrix.det_mul,det_transpose,RCLike.ofReal_real_eq_id, id_eq] using
      g.isHermitian.det_eq_prod_eigenvalues
  have e : energy M = ∑ i, x i := by
    rw [←trace_gram]
    exact g.isHermitian.trace_eq_sum_eigenvalues
  have t : ∀ i ∈ (univ : Finset I), x i ≠ 0 := prod_ne_zero_iff.mp (by rw [←p];positivity)
  have s := sum_le_sum (s:=univ) fun i hi =>
    show log (x i) ≤ (2*log c-1)+x i/c^2 from by
      linarith only [tangent ((g.eigenvalues_nonneg i).lt_of_ne (t i hi).symm) hc]
  rw [←log_prod t,←p,log_pow,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    ←sum_div,←e] at s
  simpa only [Nat.cast_ofNat] using s

/-- A comparison with a free positive scale. -/
theorem compare (b q : ℕ) (Z G : Matrix I J ℤ) {c : ℝ} (hc : 0 < c) :
    let B := approx b q Z G
    q*(B.rank:ℝ)*log 2 ≤ (q+(b:ℝ))*(cast Z).rank*log 2 +
      (B.rank*(2*log c - 1) + energy B / c^2)/2 := by
  let B := approx b q Z G
  obtain ⟨r,t,hr,ht,h⟩ := minor B
  have a := log_lower b q (Z.submatrix r t) (G.submatrix r t) h
  have u := log_upper (B.submatrix r t) h hc
  rw [Fintype.card_fin] at a u
  have p : (q+(b:ℝ))*(cast (Z.submatrix r t)).rank*log 2 ≤
      (q+(b:ℝ))*(cast Z).rank*log 2 := by
    have w : (cast (Z.submatrix r t)).rank ≤ (cast Z).rank :=
      rank_submatrix_le (cast Z) r t
    gcongr
  have v := div_le_div_of_nonneg_right (energy_sub B hr ht) (sq_nonneg c)
  change q*(B.rank:ℝ)*log 2 ≤ _ + (B.rank*(2*log c - 1) + energy B / c^2)/2
  change (q:ℝ)*B.rank*log 2 ≤ _ + log |(B.submatrix r t).det| at a
  linarith only [a,u,p,v]

end Spread.ATG
