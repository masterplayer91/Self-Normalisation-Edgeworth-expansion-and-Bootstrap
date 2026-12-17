import HD44.XFExpand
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

def shift (P : RowLaw p) (n : ℕ) [NeZero n] (q a : ℝ) (θ : Vec p) (X : Rows n p) :=
  -(∑ j, θ j*(polynomials P n q a j X-baseLevel P n q a j))

theorem shift_formula (P : RowLaw p) (q a : ℝ) (θ : Vec p) (X : Rows n p) :
    shift P n q a θ X =
      ∑ g, contract (fun j => jets n (movingFace P n q a j)) θ 1 (√(Dsize n p)) g *
        ∏ i,centered P X (slot g i) := by
  simp only [shift,poly_decomp,add_sub_cancel_left,contract,←mul_div_assoc,←sum_div,
    mul_assoc,←mul_sum]
  simp only [sum_mul,mul_sum,mul_assoc]
  rw [sum_comm (f:=fun g j => _ * (θ j * _))]
  simp only [←mul_sum]
  ring

theorem pair_formula (P : RowLaw p) (q a : ℝ) (θ d : Vec p) (X : Rows n p) :
    polyPart P (faceCoef P n q a θ d) X =
      Uniform.Cubic.pair (shift P n q a θ X) (shift P n q a d X) := by
  simp only [polyPart,faceCoef,MarkLF.faceCoef,Uniform.Cubic.pair,shift_formula]
  push_cast
  rw [sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

theorem transform_avg (P : RowLaw p) (q a : ℝ) (s θ : Vec p) (v : I → ℝ)
    (D : Set (Rows n p)) :
    Retain.transform P (polynomials P n q a) (baseLevel P n q a) D s θ I v =
      ∫ X in D,rawWave P n (signDir s θ) (signDir s (extendI I v)) X *
        Complex.exp (polyPart P (faceCoef P n q a θ (extendI I v)) X) ∂sample P n := by
  apply integral_congr_ae
  filter_upwards with X
  simp only [inside,Retain.point,rawWave,pair_formula,Uniform.Cubic.pair,shift,signDir,
    mul_sub,sum_sub_distrib,mul_assoc,←Complex.exp_add,Complex.ofReal_sub,Complex.ofReal_neg]
  congr 1
  ring

theorem shift_cap (an : 0 ≤ A) (rn : 0 ≤ R) (ln : 0 ≤ L)
    (ready : ObservedReady P n q a A R T κ J c L G F)
    (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (hd : (L+1)*(A*R^3) ≤ Dsize n p)
    (d : Vec p) (X : Rows n p) (hx : X ∈ region n F R) :
    (polyPart P (faceCoef P n q a θ d) X).re ≤ (I.card:ℝ)*Dsize n p := by
  have dx := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have xp := Real.sqrt_pos.mpr dx
  rw [pair_formula]
  simp only [Uniform.Cubic.pair,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  refine (le_abs_self _).trans ?_
  rw [shift,abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ =>
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (region_faces ready.1 ready.2.1
      ready.2.2.1 rn X hx j) (abs_nonneg (θ j)))).trans ?_)
  rw [←sum_mul]
  refine (mul_le_mul_of_nonneg_right (l1_tilt ht tp ln) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg I.card))
  rw [mul_assoc _ (√(Dsize n p)),mul_div_cancel₀ _ xp.ne']
  exact le_of_eq (by ring)

end Annulus
end HD44.Six.Counts.SparseRank.Pop
