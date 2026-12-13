module

public import Spread.ATGKeep

/-! Finite-block estimates. The proof only uses the second moment of
the information under a uniform input and a count of heavy outputs. -/
@[expose] public section
noncomputable section
namespace Spread.ATG
open Matrix Finset Real
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [Nonempty J]

def tailCost (f : J → I) (n : ℕ) (δ : ℝ) := dispersion f / (n * δ^2)

omit [Fintype I] in
lemma tail_eq (f : J → I) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) :
    avg (fun x => (((n:ℝ)*δ)^2)⁻¹ * fluct n (centered f) x ^ 2) = tailCost f n δ := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [avg_mul,fluctuation,tailCost]
  field_simp

lemma cover_bound (f : J → I) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hd : 0 < δ)
    (t : Word n I → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
    exp (n*(entropy f-δ)) * (avg (fun x => t (copies n f x))-tailCost f n δ) ≤ ∑ i, t i := by
  let a := exp (n*(entropy f-δ))
  let g := copies n f
  let u (i : Word n I) := if a*mass g i ≤ 1 then t i else 0
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hp' : 0 < ((n:ℝ)*δ)^2 := by positivity
  have h (x : Word n J) : t (g x) ≤ u (g x) + (((n:ℝ)*δ)^2)⁻¹ * fluct n (centered f) x ^ 2 := by
    by_cases hx : a*mass g (g x) ≤ 1
    · rw [show u (g x) = t (g x) from ite_eq_left hx]
      exact le_add_of_nonneg_right (by positivity)
    rw [show u (g x) = 0 from ite_eq_right hx,zero_add]
    have ha : info g x < n*(entropy f-δ) := by
      have r := log_pos (lt_of_not_ge hx)
      rw [log_mul (exp_pos _).ne' (mass_pos g x).ne',log_exp] at r
      unfold info
      linarith
    rw [show g = copies n f from rfl, info_sum] at ha
    have w : (n:ℝ)*δ ≤ -fluct n (centered f) x := by linarith
    have v := pow_le_pow_left₀ (mul_pos hp hd).le w 2
    rw [neg_sq] at v
    exact (ht _).2.trans (by rw [←div_eq_inv_mul,one_le_div hp'];exact v)
  have z := avg_mono h
  rw [avg_add, tail_eq f hn hd] at z
  have w := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr z) (show 0 ≤ a from (exp_pos _).le)
  refine w.trans ?_
  rw [regroup g u,mul_sum]
  apply sum_le_sum
  intro i _
  rw [←mul_assoc]
  unfold u
  split
  · exact mul_le_of_le_one_left (ht i).1 (by assumption)
  · rw [mul_zero];exact (ht i).1

theorem finite_lower (f : J → I) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hd : 0 < δ)
    (b : ℕ) {q : ℕ} (hq : 1 ≤ q) (ε : ℝ) :
    floorCost q * (exp (n*(entropy f-δ)) * (1-ε^2-tailCost f n δ)) ≤
      price b q * optimum (copies n f) b q ε := by
  obtain ⟨Z,G,h,hz⟩ := attain (copies n f) b q ε
  obtain ⟨t,ht,hj,hr⟩ := fractional (copies n f) b hq Z G
  rw [←hz]
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ (cover_bound f hn hd t ht))
    (floorCost_pos hq).le).trans hr
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine sub_le_sub ?_ le_rfl
  rw [avg,le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card (Word n J))]
  rw [Fits] at h
  linarith


theorem finite_upper (f : J → I) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hd : 0 < δ)
    (b q : ℕ) {ε : ℝ} (he : tailCost f n δ ≤ ε^2) :
    (optimum (copies n f) b q ε:ℝ) ≤ exp (n*(entropy f+δ)) := by
  let a := exp (n*(entropy f+δ))
  let g := copies n f
  let s := univ.filter (fun i => 1 ≤ a*mass g i)
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hp' : 0 < ((n:ℝ)*δ)^2 := by positivity
  have size : (s.card:ℝ) ≤ a := by
    calc
      (s.card:ℝ) = ∑ _i ∈ s, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ s, a*mass g i := sum_le_sum fun _ hi => (mem_filter.mp hi).2
      _ ≤ ∑ i, a*mass g i := sum_le_sum_of_subset_of_nonneg (subset_univ s)
        fun i _ _ => mul_nonneg (exp_pos _).le (mass_nonneg _ _)
      _ = a := by rw [←mul_sum,mass_sum,mul_one]
  have h (x : Word n J) : (if g x ∈ s then (0:ℝ) else 1) ≤
      (((n:ℝ)*δ)^2)⁻¹ * fluct n (centered f) x ^ 2 := by
    by_cases hx : g x ∈ s
    · rw [ite_eq_left hx]
      positivity
    rw [ite_eq_right hx]
    have u : a*mass g (g x) < 1 := lt_of_not_ge fun e =>
      hx (mem_filter.mpr ⟨mem_univ _,e⟩)
    have ha : n*(entropy f+δ) < info g x := by
      have r := log_neg (mul_pos (exp_pos _) (mass_pos g x)) u
      rw [log_mul (exp_pos _).ne' (mass_pos g x).ne',log_exp] at r
      unfold info
      linarith
    rw [show g = copies n f from rfl,info_sum] at ha
    have w : (n:ℝ)*δ ≤ fluct n (centered f) x := by linarith
    rw [←div_eq_inv_mul,one_le_div hp']
    exact pow_le_pow_left₀ (mul_pos hp hd).le w 2
  have z := avg_mono h
  rw [tail_eq f hn hd] at z
  have ok : Fits g b q ε (keep g b s) 0 := by
    rw [Fits,keep_loss]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card (Word n J))).mp (z.trans he)
  refine le_trans ?_ size
  exact_mod_cast (optimal ok).trans (keep_rank g b s)

end Spread.ATG
