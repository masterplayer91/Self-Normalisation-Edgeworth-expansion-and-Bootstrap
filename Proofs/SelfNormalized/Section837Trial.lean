import SelfNormalized.Section837Score
import SelfNormalized.Section837Price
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
open Base
variable {m : ℕ} [NeZero p] [NeZero k] [NeZero m] [NeZero (k+m)]

/-- Specialize the actual double-bootstrap coverage reduction to the
coefficients computed from the nominal signed orthants. -/
theorem calibrated_transfer (law : dataClass P M κ K)
    (mn : 0 ≤ M) (bn : 0 ≤ B) (ln : 0 ≤ L) (dn : 1 ≤ D)
    (hl : 0 < l) (ld : l ≤ D) (sl : 1+|s| ≤ L*√D)
    (ν : ProbabilityMeasure ℝ) (G : Set (Rows (k+m) p)) (u : Rows (k+m) p → ℝ)
    (η a f : ℝ) (fp : 0 < f)
    (size : mass (linearArray (k+m) P F s f⁻¹) ≤ √l)
    (gb : responseScale (k+m) P F s l*l/f ≤ B*√D)
    (root : calibrationLevel (k+m) P F s f⁻¹ = a) :
    let N := k+m
    let d := √(l/(N:ℝ))
    let R₀ := responseScale N P F s l
    let W := fittedWeights N P F s f⁻¹ l hl size
    let τ := fourth ν
    let H := scoreFn (P:Measure (Fin p → ℝ)) τ d W.forms.quad W.forms.cube W.forms.envelope W.lin
    let Z := fun x : Rows N p => maximum .upper x + (R₀*l/f)*empirical H x
    let R := fun x => W.radius N D M τ B L d H (halves k m x).1 +
                      W.radius N D M τ B L d H (halves k m x).2
    let μ := Base.sample P N
    (∀ x ∉ G, ∃ e h : ℝ,
      let J := fun v => f*impulse W l (f⁻¹*R₀) x v
      let b := gaussianMaxCDF F s + gCorrection P F x s
      let T := tCorrection P F x s f⁻¹ ν
      ThreeTrials ν x J s f b T e h ∧ Scale η a f b T e h ∧ 7*e ≤ f*u x) →
    |μ.real {x | wildDouble ν .upper x η a} - a| ≤
      ((6*M+M)*(l^2/N) + μ.real G + μ.real (closeBand Z (fun x => R x + u x) s)) +
      |μ.real {x | Z x ≤ s} - a| := by
  intro N d R₀ W τ H Z R μ tests
  have mom : Moments (P:Measure (Fin p → ℝ)) M :=
    ⟨fun j => (law.1 j).1,fun j => (law.1 j).2.2.1,fun j => (law.1 j).2.2.2⟩
  have gn := div_nonneg (mul_nonneg (responseScale_pos (k+m) P F s l).le hl.le) fp.le
  refine by_trials (k:=k) (l:=m) W mom mn bn ln dn hl ld gn gb sl τ ν G u η a f fp ?_
  intro x hx
  obtain ⟨e,h,tr,sc,eq⟩ := tests x hx
  exact ⟨_,_,_,e,h,tr,sc,calibrated_score law hl size root x ν,eq⟩

#print axioms calibrated_transfer
end OrdinaryWildThreeHalves.Calibration.Endpoints
