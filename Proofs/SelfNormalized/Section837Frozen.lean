import SelfNormalized.Section837Trial
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open WildOrthantGeometry (bil)
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {u : Fin k ↪ Fin p}
variable {ι : Type*} [Fintype ι] (w : Weights ι p)
variable {ν : ProbabilityMeasure ℝ} {l : ℝ} {ω : Fin p → ℝ}
open OrdinaryWildThreeHalves.AdaptiveSieve
open EvenFit (fitStd fitFactor fitDual)
open EvenFit.One (fullCDF gramResponse)
open EvenFit.One.Trilinear (cubicResponse centeredCDF)
open EvenFit.One.Refit
open WildOrthantGeometry (orthant)
variable {s β : ℝ}
open EvenFit (Table outer affinePartial affineLayer)
open EvenFit.One.Trilinear (Cubic cubicLayer tensor monomial)
open scoped BigOperators
open EvenFit.One (fullTerm)
open EvenFit.One.Trilinear (weightedLayer weightedBase weightedMoment base_rows)
open EvenFit (gramDiff pop)
open WildCountSupport.PopulationAssembly (standardArray)
variable {z cost : Fin p → ℝ} {v q : ℝ} {I : Finset (Fin p)}

theorem doubled_cover (b : 0 ≤ B) (j : J.Nonempty) :
    2*cover (padded F l) B J ≤ cover (padded F l) (2*B) J := by
  have d := joint_nn (padded_nn F l) J
  unfold cover
  rw [mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2)
      (card_pos.mpr j).ne') (pow_nonneg b _)) d

theorem upper_cover (b : 1 ≤ B) (t0 : l ≤ t) (J : Finset (Fin p)) :
    |upperIntersection F J t| ≤ cover (padded F l) B J := by
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  have n : 0 ≤ upperIntersection F J t := measureReal_nonneg
  have a : upperIntersection F J t ≤ upperIntersection F J l :=
    measureReal_mono (fun _ h i hi => lt_of_le_of_lt t0 (h i hi))
  rw [abs_of_nonneg n]
  have d : upperIntersection F J l ≤ joint (padded F l) J :=
    (le_add_of_nonneg_right (show 0 ≤ reserve J by unfold reserve;positivity)).trans
      (padded_joint F l J)
  exact (a.trans d).trans (le_mul_of_one_le_left (joint_nn (padded_nn F l) J) (one_le_pow₀ b))

def frozen (P : ProbabilityMeasure (Fin p → ℝ)) (F : Matrix (Fin p) (Fin p) ℝ)
    (y : Rows n p) (s β t : ℝ) (ν : ProbabilityMeasure ℝ) (J : Finset (Fin p)) :=
  upperIntersection F J t + signedCorrection P F y s β ν J

theorem frozen_major (b : 1 ≤ B) (t0 : l ≤ t) {r : ℝ} (r0 : 1 ≤ r)
    (bd : J.Nonempty → |signedCorrection P F y s β ν J| ≤ r * cover (padded F l) B J) :
    |frozen P F y s β t ν J| ≤ r * cover (padded F l) (2*B) J := by
  have bn := zero_le_one.trans b
  have rn := zero_le_one.trans r0
  have up := upper_cover (F:=F) b t0 J
  have cn := cover_nn (padded_nn F l) bn J
  unfold frozen
  by_cases e : J.Nonempty
  · refine (abs_add_le ..).trans ((add_le_add up (bd e)).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (doubled_cover bn e) rn)
    nlinarith only [mul_nonneg (sub_nonneg.mpr r0) cn]
  rw [Finset.not_nonempty_iff_eq_empty.mp e,signed_zero,add_zero]
  exact (upper_cover (F:=F) (by linarith : 1 ≤ 2*B) t0 ∅).trans
    (le_mul_of_one_le_left (cover_nn (padded_nn F l) (by positivity) _) r0)

theorem frozen_shift (e : J.Nonempty) :
    approximation P F (ordered J) y s s β ν (fun i => F (ordered J i)) (flatCut s) =
      frozen P F y s β s ν J := by
  unfold frozen signedCorrection nominal
  rw [if_neg e.ne_empty]
  ring

theorem unshifted (P : ProbabilityMeasure (Fin p → ℝ))
    (F : Matrix (Fin p) (Fin p) ℝ) (y : Rows n p) (s : ℝ) (ν : ProbabilityMeasure ℝ) :
    tCorrection P F y s 0 ν = 0 := by simp [tCorrection,rowPay]

#print axioms frozen_major
end OrdinaryWildThreeHalves.Calibration.Endpoints
