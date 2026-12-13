module

public import Spread.ATGTypical

/-! The rate of the least rank for repeated use of a finite map is
the output Shannon entropy. Natural logarithms give nats. Dividing
both sides of the limit by log 2 expresses the same theorem in bits. -/
@[expose] public section
noncomputable section
namespace Spread.ATG
open Filter Real
open scoped Topology
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [Nonempty J]

lemma cost_bound (b : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    price b q ≤ floorCost q * (4*(1+(b:ℝ)/q)) := by
  have h : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hp : 0 < (q:ℝ) := by linarith
  have l := mul_nonneg (sub_nonneg.mpr h) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have g := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have m : (q:ℝ)*log 2 ≤ floorCost q*4 := by
    rw [floorCost]
    linarith
  rw [show price b q = (q:ℝ)*log 2*(1+(b:ℝ)/q) by rw [price];field_simp,←mul_assoc]
  exact mul_le_mul_of_nonneg_right m (by positivity)

omit [Fintype I] [Nonempty J] in
lemma tail_zero (f : J → I) (δ : ℝ) :
    Tendsto (fun n => tailCost f n δ) atTop (𝓝 0) := by
  simp only [tailCost,div_mul_eq_div_div_swap]
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma rank_control (f : J → I) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hd : 0 < δ)
    (b : ℕ) {q : ℕ} (hq : 1 ≤ q) {ε κ : ℝ} (hk : κ ≤ 1-ε^2-tailCost f n δ) :
    exp (n*(entropy f-δ)) * κ ≤ (4*(1+(b:ℝ)/q)) * optimum (copies n f) b q ε := by
  apply le_of_mul_le_mul_left _ (floorCost_pos hq)
  have h := (finite_lower f hn hd b hq ε).trans
    (mul_le_mul_of_nonneg_right (cost_bound b hq) (Nat.cast_nonneg _))
  rw [mul_assoc (floorCost q) (4*_)] at h
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk (exp_pos _).le)
    (floorCost_pos hq).le).trans h

lemma rate_control (f : J → I) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hd : 0 < δ)
    (b : ℕ) {q : ℕ} (hq : 1 ≤ q) {ε κ : ℝ} (hk : κ ≤ 1-ε^2-tailCost f n δ)
    (hk' : 0 < κ) :
    n*(entropy f-δ) - (log 4-log κ+log (1+(b:ℝ)/q)) ≤
      log (optimum (copies n f) b q ε) ∧ 0 < (optimum (copies n f) b q ε:ℝ) := by
  have e := rank_control f hn hd b hq hk
  have h : 0 < exp (n*(entropy f-δ)) * κ := mul_pos (exp_pos _) hk'
  have u : 0 < 1+(b:ℝ)/q := by positivity
  have v : 0 < 4*(1+(b:ℝ)/q) := by positivity
  have r := pos_of_mul_pos_right (h.trans_le e) v.le
  have l := log_le_log h e
  rw [log_mul (exp_pos _).ne' hk'.ne',log_exp,log_mul v.ne' r.ne',
    log_mul (by norm_num : (4:ℝ)≠0) u.ne'] at l
  exact ⟨by linarith,r⟩

theorem rank_rate (f : J → I) (b q : ℕ → ℕ) (hq : ∀ n, 1 ≤ q n)
    (hcost : Tendsto (fun n => log (1+(b n:ℝ)/q n)/n) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) (hlt : ε < 1) :
    Tendsto (fun n : ℕ => log (optimum (copies n f) (b n) (q n) ε) / n)
      atTop (𝓝 (entropy f)) := by
  let κ := (1-ε^2)/2
  have hk : 0 < κ := by dsimp [κ];nlinarith
  have small (δ : ℝ) : ∀ᶠ n in atTop, κ ≤ 1-ε^2-tailCost f n δ := by
    filter_upwards [(tail_zero f δ).eventually_lt_const hk] with n h
    dsimp [κ] at *
    linarith
  rw [tendsto_order]
  constructor
  · intro a ha
    let δ := (entropy f-a)/2
    have hd : 0 < δ := by dsimp [δ];linarith
    have hpen : Tendsto (fun n => (log 4-log κ+log (1+(b n:ℝ)/q n))/n) atTop (𝓝 0) := by
      have e : Tendsto (fun n : ℕ => (log 4-log κ) / n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [add_div,add_zero] using e.add hcost
    filter_upwards [eventually_gt_atTop 0,small δ,hpen.eventually_lt_const hd] with n hn hs hp
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have hl := (rate_control f hn hd (b n) (hq n) hs hk).1
    rw [div_lt_iff₀ hnr] at hp
    rw [lt_div_iff₀ hnr]
    dsimp [δ] at hp hl
    linarith only [hp,hl]
  · intro a ha
    let δ := (a-entropy f)/2
    have hd : 0 < δ := by dsimp [δ];linarith
    filter_upwards [eventually_gt_atTop 0,small δ,
      (tail_zero f δ).eventually_lt_const (pow_pos he 2)] with n hn hs hp
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have hr := (rate_control f hn hd (b n) (hq n) hs hk).2
    have hv := log_le_log hr (finite_upper f hn hd (b n) (q n) hp.le)
    rw [log_exp] at hv
    rw [div_lt_iff₀ hnr]
    refine hv.trans_lt ?_
    rw [mul_comm a]
    exact mul_lt_mul_of_pos_left (by dsimp [δ];linarith) hnr

end Spread.ATG
