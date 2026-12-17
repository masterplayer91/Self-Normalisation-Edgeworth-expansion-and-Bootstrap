import HD44.XFMass
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Osc Osc.Retain
open Uniform.Cubic (On len extendI)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace Annulus
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {b ρ M K κ E G L N A B t u a C q c T R H : ℝ}
variable {I : Finset (Fin p)} {θ z s : Vec p}
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {f g : Ω → ℂ}

open Correction Osc.Cubic.Observed
open Uniform.Cubic (cutoff_log small_order scale_sq signDir pair outside)
variable {U : ℝ}
variable {d : Vec p} {F : Fin p → Osc.Cubic p} {v : I → ℝ}
variable {w : Tuple p → ℂ} {J δ m : ℝ} {D : Set (Rows n p)}
open Uniform.Cubic (contract contract_le l1_tilt dir_l1_general inside)

theorem price_choice (mn : 0 ≤ M) (bp : 0 < b) (ru : ρ < 1) (en : 0 ≤ E)
    (up : 3 ≤ U) (K L : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ E+1+1/reserve U^3+18*price M K L ≤ gapConstant b ρ/8*H^2 := by
  have gp := gap_pos bp ru
  have pp : 0 < price M K L := price_pos mn
  have rp := reserve_pos up
  let v := (E+1+1/reserve U^3+18*price M K L)/(gapConstant b ρ/8)
  have vn : 0 ≤ v := by unfold v; positivity
  refine ⟨1+v,le_add_of_nonneg_right vn,?_⟩
  apply (div_le_iff₀' (by positivity)).mp
  change v ≤ (1+v)^2
  nlinarith

theorem delta_choice (up : 3 ≤ U) (bn : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ*(scale U^3*6) ≤ 1 ∧
      δ*(1+4*radius B)^3 ≤ exp (-(B+2)) := by
  have sp : 0 < scale U := by unfold scale; linarith
  have rp : 0 < radius B := by unfold radius; linarith
  refine ⟨min 1 (min (1/(scale U^3*6)) (exp (-(B+2))/(1+4*radius B)^3)),
    by positivity,min_le_left ..,?_,?_⟩
  · exact (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_left ..))
  · exact (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_right ..))

theorem large_dim (mn : 0 ≤ M) (bp : 0 < b) (ru : ρ < 1)
    (A R H K L C δ : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      2 ≤ logInv n p ∧ goalRate n p ≤ 1 ∧ goalRate n p < tiltLimit L ∧
      goalRate n p < tiltLimit (4*L) ∧ 16*M*goalRate n p ≤ gapConstant b ρ/2 ∧
      H^2 ≤ Dsize n p ∧ price M K L ≤ Dsize n p ∧
      (L+1)*(A*R^3) ≤ Dsize n p ∧ 2*C*(L+1)/δ ≤ Dsize n p := by
  let Z := max (H^2) (max (price M K L) (max ((L+1)*(A*R^3)) (2*C*(L+1)/δ)))
  let x := gapConstant b ρ/(32*(M+1))
  have gp := gap_pos bp ru
  have xp : 0 < x := by unfold x; positivity
  have l := tiltLimit_pos L
  have l' := tiltLimit_pos (4*L)
  refine ⟨min (exp (-2)^4) (min 1 (min (tiltLimit L)
    (min (tiltLimit (4*L)) (min x (exp Z ^2)⁻¹)))),by positivity,?_⟩
  intro n p _ _ rt
  simp only [lt_min_iff] at rt
  obtain ⟨g,u,a,d,e,f⟩ := rt
  have h := size_of_rate f
  simp only [Z,max_le_iff] at h
  refine ⟨(cutoff_log g).le,u.le,a,d,?_,h⟩
  have nr : 0 ≤ goalRate n p := by unfold goalRate; positivity
  linarith only [(lt_div_iff₀ (by positivity)).mp e,nr]

theorem signed_compare (law : Laws P M κ K b ρ) (mn : 0 ≤ M)
    (an : 1 ≤ A) (rn : 0 ≤ R) (ln : 0 ≤ L)
    (ready : ObservedReady P n q a A R T κ J c L G F)
    (lg : 2 ≤ logInv n p) (ko : I.card ≤ order n p) (ne : I.Nonempty)
    (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (ss : ∀ j, |s j| = 1)
    (rs : goalRate n p < tiltLimit L)
    (hd : (L+1)*(A*R^3) ≤ Dsize n p)
    (up : 3 ≤ U) (en : 0 ≤ B)
    (dn : 0 ≤ δ) (ds : δ * (scale U^3 * 6) ≤ 1)
    (dr : δ * (1+4*radius B)^3 ≤ exp (-(B+2)))
    (mass : (∑ i,‖faceCoef P n q a θ d i‖) ≤ δ*((I.card:ℝ)*Dsize n p))
    (pr : E+1+(10+cost M K L) ≤ B)
    (gp : E+1+radius B ≤ G)
    (ve : d = extendI I v) :
    ‖Retain.transform P (polynomials P n q a) (baseLevel P n q a) (region n F R)
        s θ I v - finiteWave P n (signDir s θ) (signDir s d) (faceCoef P n q a θ d)
        (MarkLF.cutoff U I n)‖ ≤ exp (-E*((I.card:ℝ)*Dsize n p)) := by
  subst d
  have red := ready.2.2.2.2
  have rare := (red.2.2 I ne ko).2.2.2.2.2.2.1
  obtain ⟨a,b⟩ := sign_tilt ss ht tp
  obtain ⟨lo,hi⟩ := cutoff_le (n:=n) up ne
  rw [transform_avg]
  exact compare _ _ _ up en
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast ne.card_pos) size_lb)
    dn ds dr mass lo hi red.1 (shift_cap (zero_le_one.trans an) rn ln ready ht tp hd _)
    (pot_bound law mn lg ko ne a b ln rs) pr rare gp

end Annulus
end HD44.Six.Counts.SparseRank.Pop
