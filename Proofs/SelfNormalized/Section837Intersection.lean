import SelfNormalized.Section837Frozen
import SelfNormalized.Section837Compare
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

/-- Assemble the signed estimate at either endpoint.  Only the fitted
law appears in the two analytic comparisons. -/
theorem frozen_intersection [NeZero n] [NeZero p] (law : dataClass P M κ K)
    (kp : 0 < κ) (up : 0 < K) (small : logSize n p^3/n ≤ 1)
    (fac : ∀ i j,(∑ a,F i a*F j a)=correl P i j)
    (b : 1 ≤ B) (t0 : l ≤ t) (cn : ∀ j,0 ≤ cost j)
    (h : ResponseMatch w P F x y s r α β)
    (center : |gaussianMaxCDF F t + (gCorrection P F y s+tCorrection P F y s β ν)-v| ≤ q) :
    let m := lastIndex (rate n p)
    let lawSet := schedule L 10
    let admittedSet := ordinarySet lawSet cost
    let W := cover (padded F l) B
    let g := signedCorrection P F y s β ν
    let price := fun J => (∑ j ∈ J,cost j)*W J
    let a := fun (J : Finset (Fin p)) (z : Fin p → ℝ) =>
      approximation P F (ordered J) y t s β ν (fun i => F (ordered J i)) (shifted J t z)
    (∀ J ⊆ admittedSet, J.Nonempty → |g J| ≤ W J) →
    (∀ J : Finset (Fin p), J.card ≤ m → J.Nonempty →
      |g J| ≤ (1+∑ j ∈ J,cost j)*W J) →
    (∀ J ⊆ admittedSet, J.Nonempty → J.card ≤ m → admissible lawSet cost J →
      ∀ u : Fin p → ℝ, u = -z ∨ u = z →
      |actual P F (ordered J) y t s β ν (shifted J t u)-a J u| ≤ price J ∧
      |a J u-frozen P F y s β t ν J| ≤ price J) →
    IntersectionEstimate ν F y (impulse w r α x) z cost m l t L (2*B) v q := by
  intro m lawSet admittedSet W g price a retain restore localBound
  refine ⟨g,signed_zero,?_,?_,?_,?_⟩
  · unfold g m
    rw [nominal_center small law kp up fac]
    exact center
  · intro J ji
    have e := frozen_major (F:=F) (P:=P) (y:=y) (s:=s) (β:=β) (ν:=ν)
        (J:=J) b t0 (le_refl (1:ℝ)) (by simpa only [one_mul] using retain J ji)
    rw [one_mul] at e
    exact e
  · intro J jm
    exact frozen_major b t0
      (le_add_of_nonneg_right (sum_nonneg (fun i _ => cn i))) (restore J jm)
  · intro J ji jn jm ja u hu
    obtain ⟨ha,hb⟩ := localBound J ji jn jm ja u hu
    rw [actual_eq w h] at ha
    apply (abs_sub_le _ (a J u) _).trans
    refine (add_le_add ha hb).trans ?_
    change price J + price J ≤ _
    unfold price W
    rw [← mul_add,← two_mul]
    exact mul_le_mul_of_nonneg_left (doubled_cover (zero_le_one.trans b) jn)
      (sum_nonneg (fun i _ => cn i))
#print axioms frozen_intersection
end OrdinaryWildThreeHalves.Calibration.Endpoints
