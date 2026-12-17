import HD44.IntegratedBill
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

theorem band_meas (r : ℝ) : MeasurableSet (Window.band r) :=
  measurableSet_Icc.compl.inter (measurableSet_le measurable_id.abs measurable_const)

theorem band_mem {z : ℝ} (h : z ∈ Window.band r) :
    1 ≤ |z| ∧ |z| ≤ lastFrequency r := by
  have i : z ∉ Set.Icc (-1:ℝ) 1 := h.1
  exact ⟨le_of_not_ge (fun b => i (abs_le.mp b)),h.2⟩

theorem density_le (u : ℝ) : gaussianPDFReal 0 1 u ≤ dens0 := by
  rw [density]
  exact mul_le_of_le_one_right dens0_pos.le (exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))

theorem kernel_bill (un : 0 ≤ u) (vn : 0 ≤ v) (wn : 0 ≤ w) (r z : ℝ)
    (hx : a ≤ u*exp (-c*z^2)+v/(n:ℝ)^2+w*localFee n p z) :
    gaussianPDFReal 0 1 (r*z)*a ≤ bill n p r c u v w z := by
  apply (mul_le_mul_of_nonneg_left hx (gaussianPDFReal_nonneg _ _ _)).trans
  unfold bill
  linarith only [mul_le_mul_of_nonneg_right (density_le (r*z)) (mul_nonneg un (exp_pos (-c*z^2)).le),
    mul_le_mul_of_nonneg_right (density_le (r*z)) (mul_nonneg wn (fee_nn (n:=n) (p:=p) z))]

theorem band_bound (loc : Location n p q T)
    (mf : ∀ j,Measurable (F j)) (i k : Fin n) (y : Vec p × Vec p)
    (cp : 0 < c) (un : 0 ≤ u) (vn : 0 ≤ v) (wn : 0 ≤ w)
    (dec : ∀ t, 1 ≤ |t| → |t| ≤ lastFrequency (goalRate n p / q) →
      ‖χ P q T s F j i k y t‖ ≤ u*exp (-c*t^2)+v/(n:ℝ)^2+w*localFee n p t) :
    bandCost P q T s F j (frozen i k y) ≤ globalCost T c u v w := by
  have m := frozen_meas i k y
  have it : Integrable (fun x => exp (exponent q T s j (frozen i k y) x)) (sample P n) :=
    (tilt_bound m q T s j).int _
  haveI : IsProbabilityMeasure ((sample P n).tilted (exponent q T s j (frozen i k y))) :=
    isProbabilityMeasure_tilted it
  have ik := integrand_finite ((sample P n).tilted (exponent q T s j (frozen i k y)))
    (offset_m (q:=1) (j:=j) (s:=s) m mf) (BD.const 1) (div_pos (goal_pos (n:=n) (p:=p)) loc.sp)
  obtain ⟨bi,bc⟩ := bill_bound loc cp u vn wn
  have bn (z : ℝ) : 0 ≤ bill n p (goalRate n p / q) c u v w z := by
    have a := dens0_pos
    have b := gaussianPDFReal_nonneg 0 1 (goalRate n p/q*z)
    have f := fee_nn (n:=n) (p:=p) z
    unfold bill; positivity
  refine (setIntegral_mono_on ik.integrableOn bi.integrableOn (band_meas _) ?_).trans
    ((setIntegral_le_integral bi (ae_of_all _ bn)).trans bc)
  intro z hz
  exact kernel_bill un vn wn _ z (dec z (band_mem hz).1 (band_mem hz).2)

def affineCost (b ρ T : ℝ) := let c := lossRate b ρ T
  globalCost T c (exp (2*c)) (exp (2*c)*(2/c^2)) 0

theorem affine_band (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (small : goalRate n p < room M H T b ρ)
    (mf : ∀ j,Measurable (F j)) (add : Additive F H)
    (ss : |s|=1) (j : Fin p) (i k : Fin n) (y : Vec p × Vec p) :
    bandCost P q T s F j (frozen i k y) ≤ affineCost b ρ T := by
  let c := lossRate b ρ T
  have cp : 0 < c := loss_pos T bp ru
  refine band_bound loc mf i k y cp (exp_pos (2*c)).le
    (show 0 ≤ exp (2*c)*(2/c^2) by positivity) (le_refl 0) ?_
  intro t lo hi
  refine (affine_decay mn hn bp ru law loc small add ss j i k y lo hi).trans ?_
  rw [zero_mul,add_zero,mul_add,mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (damping_n cp n) (exp_pos _).le)
end Osc
end HD44.Six
