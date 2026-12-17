import HD44.XTailPoint
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (selectSigns select_abs On extendI gau len scaleB orthant blur_lower)
open Osc.Cubic.Observed (polynomials)
open Osc.Retain
open TrialPoly (innerBall)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {C M L G K H B A κ σ R T b ρ J q a c : ℝ}
variable {I : Finset (Fin p)} {x : I → ℝ} {f : Fin p → Osc.Cubic p} {Y : Faces n p}
variable {z : Vec p} {D : Set (Rows n p)}


theorem observed_signs (n : ℕ) [NeZero n] (ine : I.Nonempty)
    {g : (I → Bool) → ℝ}
    (pay : ∀ u, g u ≤ exp (-(B+20)*((I.card:ℝ)*Dsize n p))) :
    (∑ u, g u) ≤ exp (-B*((I.card:ℝ)*Dsize n p))/16 := by
  refine (sum_le_sum fun u _ => pay u).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  push_cast
  have z : (2:ℝ)^I.card ≤ exp (4*((I.card:ℝ)*Dsize n p)) :=
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4) _).trans
      (Radial.cost n I)
  refine (mul_le_mul_of_nonneg_right z (exp_pos _).le).trans ?_
  have kd := one_le_mul_of_one_le_of_one_le
    (show (1:ℝ) ≤ (I.card:ℝ) by exact_mod_cast ine.card_pos) (size_lb (n:=n) (p:=p))
  rw [←exp_add,←exp_log (by norm_num : (0:ℝ)<16),←exp_sub,exp_le_exp]
  linarith only [kd,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]

def observedCut (A R T J : ℝ) :=
  min (tiltLimit 1) (min (exp ((1+1)*A*R^3)^2)⁻¹ (exp (J*T)^2)⁻¹)

theorem observedCut_pos (A R T J : ℝ) : 0 < observedCut A R T J :=
  lt_min (tiltLimit_pos _) (lt_min (by positivity) (by positivity))

theorem observed_tail_at (rn : 0 ≤ R) (jp : 1 ≤ J)
    (hp : 1 ≤ H) (gp : 2*(observedCost M K+(B+20)+4) ≤ H)
    (rate : goalRate n p < observedCut A R T J)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (rd : ObservedReady P n q a A R T κ J c L G f)
    (ine : I.Nonempty) (io : I.card ≤ order n p) (t : Vec p) :
    (∑ u, ∫ x in Uniform.Cubic.orthant I t \ innerBall n I H,
      |signedDensity P (polynomials P n q a) (baseLevel P n q a) (Osc.Retain.region n f R) I
        (scaleB n p I.card J q) u x|) ≤ exp (-B*((I.card:ℝ)*Dsize n p))/16 := by
  have ku : 1 ≤ (I.card:ℝ) := by exact_mod_cast ine.card_pos
  obtain ⟨r₁,r₂,r₃⟩ := (show goalRate n p < tiltLimit 1 ∧
    goalRate n p < (exp ((1+1)*A*R^3)^2)⁻¹ ∧
    goalRate n p < (exp (J*T)^2)⁻¹ by simpa only [observedCut,lt_min_iff] using rate)
  obtain ⟨norm,hf,ha,_,red⟩ := rd
  obtain ⟨sp,su,_⟩ := red.2.2 I ine io
  have low := blur_lower loc ku jp (Osc.size_of_rate r₃)
  apply observed_signs n ine
  intro u
  exact radial_orthant ine hp gp (observed_density_meas P red.2.1 _ _ _ _ u)
    (observed_spatial_point law norm hf ha rn (Osc.size_of_rate r₂) r₁ ine io sp su low u) t

theorem observed_tail (M K B : ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ A R T J : ℝ, 0 ≤ R → 1 ≤ J →
    ∃ τ : ℝ, 0 < τ ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      ∀ {P : RowLaw p} {κ b ρ q a c L G : ℝ} {f : Fin p → Osc.Cubic p} {I : Finset (Fin p)},
      Laws P M κ K b ρ → Location n p q T → ObservedReady P n q a A R T κ J c L G f →
      I.Nonempty → I.card ≤ order n p → ∀ t : Vec p,
        (∑ u, ∫ x in Uniform.Cubic.orthant I t \ innerBall n I H,
          |signedDensity P (polynomials P n q a) (baseLevel P n q a) (Osc.Retain.region n f R) I
            (scaleB n p I.card J q) u x|) ≤ exp (-B*((I.card:ℝ)*Dsize n p))/16 := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (2*(observedCost M K+(B+20)+4))]
    with H hp gp
  intro A R T J rn jp
  refine ⟨_,observedCut_pos A R T J,?_⟩
  intro n p _ _ rate P κ b ρ q a c L G f I law loc rd ine io t
  exact observed_tail_at rn jp hp gp rate law loc rd ine io t

end HD44.Six.Counts.SparseRank.Tiles
