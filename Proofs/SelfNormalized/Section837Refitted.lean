import SelfNormalized.Section837Identity
import SelfNormalized.Section837Recenter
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
variable {v : Fin n → ℝ}

def refitOut (x : Rows n p) (D B : ℝ) :=
  fitBad x D B ∪ {v | squaresNoise v ∈ meanBad D (B^2+1) x}

theorem refitOut_prob [NeZero n] [NeZero p] (wt : boundedWeights ν B)
    (x : Rows n p) :
    (Base.sample ν n).real (refitOut x (logSize n p) B) ≤ 12*(logSize n p^3/n) := by
  refine (measureReal_union_le ..).trans ((add_le_add
    (fitBad_prob wt x) (square_mean_price wt x)).trans ?_)
  exact le_of_eq (by ring)

theorem refitted_bound [NeZero n] (dd : 1 ≤ D)
    (good : x ∉ originalBad M D) (ok : v ∉ refitOut x D B)
    (kn : 0 ≤ K) (ow : ∀ j,tensorWeight (responseWeights n P F s l) j ≤ ω j)
    (paid : bill (D^3/n) K (D^3/(n:ℝ)^2) ω x ≤ b)
    (rb : D^3/n ≤ b) (lo : 0 < l) (ld : l ≤ D) :
    |gCorrection P F (draw x v) s - gCorrection P F x s -
      (centeredCDF P F x v s-fullCDF P F x s)| ≤
      responseScale n P F s l*(translationCost B*b) := by
  have h (y : Rows n p) := effective_match lo 1 s y P F
  simp only [one_mul] at h
  rw [recenter_identity _ (h x) v (h _),abs_mul,abs_of_pos (responseScale_pos ..)]
  exact mul_le_mul_of_nonneg_left (translated _ dd good
    (fun z => ok (Or.inl z)) (fun z => ok (Or.inr z)) kn ow paid rb lo.le ld)
    (responseScale_pos ..).le

theorem fitted_cdf_bound [NeZero n] (law : dataClass P M κ K)
    (kp : 0 < κ) (up : 0 < K)
    (fac : ∀ i j,(∑ a,F i a*F j a)=correl P i j)
    (dd : 1 ≤ D) (good : x ∉ originalBad M D) (ok : v ∉ refitOut x D B)
    (sn : 0 ≤ A) (ow : ∀ j,tensorWeight (responseWeights n P F s l) j ≤ ω j)
    (paid : bill (D^3/n) A (D^3/(n:ℝ)^2) ω x ≤ b)
    (rb : D^3/n ≤ b) (lo : 0 < l) (ld : l ≤ D) :
    |fullCDF P F (draw x v) s - centeredCDF P F x v s| ≤
      responseScale n P F s l*(translationCost B*b) := by
  have e := refitted_bound dd good ok sn ow paid rb lo ld
  rw [full_center law kp up fac] at e ⊢
  refine le_trans (le_of_eq ?_) e
  congr 1
  ring

#print axioms refitted_bound
#print axioms fitted_cdf_bound
end OrdinaryWildThreeHalves.Calibration.Endpoints
