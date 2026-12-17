import HD44.XTailShift
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ComplexConjugate
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Uniform.Cubic (selectSigns select_abs On extendI gau len scaleB orthant blur_lower)
open Osc.Cubic.Observed (polynomials)
open TrialPoly (innerBall ball_meas)
open Tiles (spatialScale frequencyBill ballLoss)

set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {C M L G K H B A κ σ R T b ρ J q a c : ℝ}
variable {I : Finset (Fin p)} {x : I → ℝ} {f : Fin p → Osc.Cubic p} {Y : Faces n p}
variable {z : Vec p} {D : Set (Rows n p)}

variable {η : ℝ} {t : Vec p} {F : Mat p}

open Winner (dot freq)
open Tilt.Jet (Controlled massFactor massFactor_nn)
open TrialPoly (levelFloor level_pos location_lower)
variable {y s : Vec p} {h : ℝ}


variable {U : Set (I → ℝ)} {g : (I → ℝ) → ℝ} {r : ℝ}

theorem shifted_radius (loc : Location n p q T) (ne : I.Nonempty)
    (hz : ∀ i ∈ I, q*|z i-y i| ≤ B * goalRate n p) (bn : 0 ≤ B)
    (bs : B * goalRate n p ≤ 1)
    (side : r = 2*blurWidth n p I.card q ∨ r = -(2*blurWidth n p I.card q))
    (rq : |r| * q ≤ 1) :
    ∃ h : ℝ, 0 ≤ h ∧ q*h ≤ 2 ∧ (∀ i ∈ I, |z i + r - y i| ≤ h) ∧
      q*h ≤ (B+2) * (I.card:ℝ)^100 * goalRate n p := by
  have gn := (goal_pos (n := n) (p := p)).le
  have qp := loc.sp
  refine ⟨(B*goalRate n p + |r| * q)/q, by positivity, ?_, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ qp.ne']
    linarith only [bs,rq]
  · intro i hi
    rw [add_sub_right_comm]
    refine (abs_add_le ..).trans ((le_div_iff₀ qp).mpr ?_)
    rw [add_mul,mul_comm _ q]
    exact add_le_add (hz i hi) le_rfl
  · have u : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
    rw [mul_div_cancel₀ _ qp.ne', Tiles.shift_width_eq loc r side,add_mul,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right bn (one_le_pow₀ u)) gn) le_rfl

theorem shifted_envelope (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (loc : Location n p q T) (ne : I.Nonempty) (u : I → Bool)
    (hy : ∀ i ∈ I, q ≤ y i) (hz : ∀ i ∈ I, q*|z i-y i| ≤ B * goalRate n p)
    (bn : 0 ≤ B) (bs : B * goalRate n p ≤ 1)
    (side : r = 2*blurWidth n p I.card q ∨ r = -(2*blurWidth n p I.card q))
    (rq : |r| * q ≤ 1) :
    (∫ x in Uniform.Cubic.orthant I (fun i => z i + r), gaussEnvelope P I κ u x) ≤
      envelopePrice 2 T κ ^ I.card * joint (table F q) I := by
  obtain ⟨h,_,hq,zy,_⟩ := shifted_radius loc ne hz bn bs side rq
  refine envelope_orthant kp law fac loc ne u ?_
  intro i hi
  have w : h ≤ 2/q := (le_div_iff₀ loc.sp).mpr ((mul_comm _ _).le.trans hq)
  linarith only [hy i hi, w, (abs_le.mp (zy i hi)).1]

theorem shifted_integrals (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (loc : Location n p q T) (ne : I.Nonempty) (u : I → Bool)
    (hy : ∀ i ∈ I, q ≤ y i) (hz : ∀ i ∈ I, q*|z i-y i| ≤ B * goalRate n p)
    (bn : 0 ≤ B) (bs : B * goalRate n p ≤ 1)
    (side : r = 2*blurWidth n p I.card q ∨ r = -(2*blurWidth n p I.card q))
    (rq : |r| * q ≤ 1) (fi : IntegrableOn g U) (um : MeasurableSet U)
    (an : 0 ≤ A) (bd : ∀ x ∈ U, |g x| ≤ A^I.card * gaussEnvelope P I κ u x) :
    |(∫ x in Uniform.Cubic.orthant I (fun i => z i + r) ∩ U,g x) -
      ∫ x in Uniform.Cubic.orthant I y ∩ U,g x| ≤
      shiftPrice A (B+2) 0 T κ ^ I.card * goalRate n p * joint (table F q) I := by
  obtain ⟨h,hn,hq,zy,bh⟩ := shifted_radius loc ne hz bn bs side rq
  have cy : ∀ i ∈ I, q - 0/q ≤ y i := by simpa only [zero_div,sub_zero] using hy
  exact envelope_shift_rate kp law fac loc ne u cy hn hq zy fi um an bd bh

end HD44.Six.Counts.SparseRank.Pop
