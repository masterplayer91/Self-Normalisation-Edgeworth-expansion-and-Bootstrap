import HD44.XRPrice
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction Osc.Cubic.Observed
open Uniform.Cubic (pair)
open Uniform.Cubic.Weighted (Graded)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {H M C B K : ℝ} {a : Fin p → ℂ} {b : Slot p → ℂ} {d : ℕ}


open Uniform.Cubic.Weighted (unitCost)

namespace Row

theorem tighten {V N R S U e q : ℝ} (np : 1 ≤ N) (vp : 128 ≤ V) (rn : 0 ≤ R)
    (ep : 0 < e) (nr : 1 ≤ e^2*N) (us : V*e ≤ 1/8) (sc : 128*(N*R^3) ≤ V*e)
    (qn : 0 ≤ q) (qu : N*q ≤ V^2*e^4) (su : S ≤ V) (uu : U ≤ V) :
    R ≤ 1/8 ∧ 128*(N*R^6) ≤ (V*e)^4 ∧ N*(S*R^6 + U*q) ≤ (V*e)^4 ∧ N*q ≤ (V*e)^4 := by
  have vn : 0 < V := by linarith
  have nn : 0 < N := by linarith
  have rs : R ≤ 1/8 := by
    by_contra! g
    have p := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8) g.le 3).trans
      (le_mul_of_one_le_left (by positivity) np)
    linarith only [us,sc,p]
  have sqBound := pow_le_pow_left₀ (by positivity) sc 2
  have rx : 128*(N*R^6) ≤ V^2*e^4 := by
    apply le_of_mul_le_mul_left _ nn
    linarith only [sqBound, mul_le_mul_of_nonneg_left nr (by positivity : 0 ≤ V^2*e^2),
      show 0 ≤ N^2*R^6 by positivity]
  have z : V^2*e^4 ≤ (V*e)^4 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ V) (by decide))
      (by positivity)
  refine ⟨rs,rx.trans z,?_,qu.trans z⟩
  have r : N*R^6 ≤ V^2*e^4 := by linarith only [rx,show 0 ≤ N*R^6 by positivity]
  calc
    N*(S*R^6 + U*q) = S*(N*R^6) + U*(N*q) := by ring
    _ ≤ V*(V^2*e^4) + V*(V^2*e^4) :=
      add_le_add (mul_le_mul su r (by positivity) vn.le)
        (mul_le_mul uu qu (by positivity) vn.le)
    _ = (2*V)*(V^2*e^4) := by ring
    _ ≤ V^2*(V^2*e^4) := mul_le_mul_of_nonneg_right (by nlinarith only [vp]) (by positivity)
    _ = (V*e)^4 := by ring

end Row

theorem row_uniform (mn : 0 ≤ M) (hp : 1 ≤ H) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ τ : ℝ, 0 < τ ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    goalRate n p < τ → ∀ P : RowLaw p, standardRows P → Sixth (P:Measure (Vec p)) M →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ a : Fin p → ℂ, ∀ b : Slot p → ℂ, ∑ i, ‖a i‖ ≤ H*I.card → ∑ j, ‖b j‖ ≤ 3 →
    let u := B*exp ((I.card:ℝ)/4)*eps n p
    let r := rowCost M*(H*I.card)*mu n p
    let e := 8*(H*I.card)*cap n p
    u ≤ 1 ∧ r ≤ 1/8 ∧ 128*((n:ℝ)*r^3) ≤ u ∧ 128*((n:ℝ)*r^6) ≤ u^4 ∧
    n*(unitCost e*r^6 + exp 1 * ‖∫ x, raw n a x ∂(P:Measure (Vec p))‖) ≤ u^4 ∧
    n*‖∫x,raw n a x ∂(P:Measure (Vec p))‖ ≤ u^4 ∧
    n*‖(∫x,(raw n a x)^2/2 ∂(P:Measure (Vec p)))-quadSigma P n a‖ ≤ u^4 ∧
    n*‖(∫x,rawMark n b 2 x ∂(P:Measure (Vec p)))-markSigma P n b‖ ≤ u^4 ∧
    ‖∫x,rawMark n b 2 x ∂(P:Measure (Vec p))‖ ≤ 1 := by
  obtain ⟨τ,tp,t⟩ := Row.small_bill M H
  refine ⟨Row.price M H,(by norm_num : (1:ℝ) ≤ 128).trans (le_max_left ..),τ,tp,?_⟩
  intro n p _ _ rate P std mom I ine ko a b ha hb u r e
  let V := Row.price M H * exp ((I.card:ℝ)/4)
  obtain ⟨dp,hh,us⟩ := t n p rate _ ko
  have kp : 1 ≤ (I.card:ℝ) := by exact_mod_cast ine.card_pos
  obtain ⟨vp,mv,ev,ce,hv,sc⟩ := Row.bill_control mn hp kp hh
  change 128 ≤ V at vp
  change M ≤ V at mv
  have vn : 0 < V := by linarith only [vp]
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have nr : 1 ≤ eps n p^2*n := (one_le_pow₀ size_lb).trans_eq Uniform.Cubic.scale_sq.symm
  have rn : 0 ≤ r := by
    have rc := rowCost_one mn
    have mp := mu_pos (n:=n) (p:=p)
    unfold r
    positivity
  have ep := eps_pos (n:=n) (p:=p)
  have qu := raw_bias n mn std mom ha
  rw [← rate_eq] at qu
  have qb := qu.trans (mul_le_mul_of_nonneg_right (mul_le_mul hv mv mn vn.le)
    (pow_nonneg ep.le 4))
  change (n:ℝ) * _ ≤ V*V * eps n p^4 at qb
  rw [← sq] at qb
  obtain ⟨rs,rx,tail,mean⟩ := Row.tighten np vp rn ep nr us sc (norm_nonneg _) qb ce ev
  refine ⟨us.trans (by norm_num),rs,sc,rx,tail,mean,(quadSigma_bound n mn mom ha).trans ?_,
    (markSigma_bound n mn mom hb).trans ?_,mark_second_one P n dp hb⟩
  all_goals
    have xc : 4*M ≤ V^2 := by nlinarith only [vp,mv]
    rw [← rate_eq]
    refine le_trans (b:=V^2 * (eps n p^4 * V^2)) (mul_le_mul ?_
      (mul_le_mul_of_nonneg_left xc (by positivity)) (by positivity) (sq_nonneg _))
      (le_of_eq (by change _ = (V * eps n p)^4; ring))
  · exact pow_le_pow_left₀ (by positivity) hv _
  · nlinarith only [vp]

end HD44.Six.Counts.SparseRank.Pop
