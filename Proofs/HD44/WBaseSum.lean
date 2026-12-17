import HD44.WBaseSumTail
import HD44.WBaseSumSigns
import HD44.WBase
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open TrialPoly (innerBall ball_meas)
open Winner (freq)
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ T q t G R η : ℝ}
variable {s d θ : Vec p} {x : I → ℝ}

open BaseSum

/-- Summing over signs recovers the unsigned Gaussian diagonal. The
uniform spatial truncation costs at most one eighth of the block allowance. -/
theorem base_sum (kp : 0 < κ) (_ku : 0 < K) (T : ℝ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], ∀ {M b ρ q t η : ℝ}
      {P : RowLaw p} {Y : Rows n p} {I : Finset (Fin p)},
    0 ≤ M → Laws P M κ K b ρ → Regime n p M κ → Mill.design P M Y →
    Tilt.Central n (trim Y) q η T t → I.Nonempty → I.card ≤ order n p →
    ∀ R, R₀ ≤ R →
      |(∑ u : I → Bool, ∫ x in Uniform.Cubic.orthant I (boundAt (trim Y) q t) ∩ innerBall n I R,
        baseDensity Y I κ u x) - diagonal n (trim Y) q t I| ≤
        exp (-blockExponent n p I.card T κ)/8 := by
  let G := massCost T κ + 5 + 8
  refine ⟨max 1 (2*(BaseSum.cost K κ+(G+1)+4)),le_max_left ..,?_⟩
  intro n p hn hp M b ρ q t η P Y I mn law r des cent ne io R hb
  obtain ⟨hr,gp⟩ := max_le_iff.mp hb
  have cl := close_trimmed r.small des mn (by norm_num : (1:ℝ) ≤ 4)
  rw [←signed_base_sum cent I,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ =>
    exp (-(G+1)*((I.card:ℝ)*Dsize n p))) ?_).trans ?_)
  · intro u _
    let y := boundAt (trim Y) q t
    obtain ⟨ii,hi⟩ := base_density mn kp law r cl io u y
    rw [←hi,←integral_inter_add_diff (ball_meas n I R)
      (ii.integrableOn (s:=Uniform.Cubic.orthant I y)),←sub_sub,sub_self,zero_sub,abs_neg]
    refine le_trans ?_ (BaseSum.outside mn kp law r des ne io u y hr gp)
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ:=volume.restrict
        (Uniform.Cubic.orthant I y \ innerBall n I R)) (baseDensity Y I κ u))
  · rw [sum_const,card_univ,nsmul_eq_mul]
    refine (Uniform.Cubic.signs_pay I n G).trans ?_
    have k : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
    have kd := one_le_mul_of_one_le_of_one_le k (size_lb (n:=n) (p:=p))
    have fee : 8 ≤ exp (8*((I.card:ℝ)*Dsize n p)) := by
      linarith only [kd,add_one_le_exp (8*((I.card:ℝ)*Dsize n p))]
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
    refine (mul_le_mul_of_nonneg_left fee (exp_pos _).le).trans_eq ?_
    unfold G blockExponent
    rw [←exp_add]
    congr 1
    ring

end HD44.Six.Counts.SparseRank.Tiles
