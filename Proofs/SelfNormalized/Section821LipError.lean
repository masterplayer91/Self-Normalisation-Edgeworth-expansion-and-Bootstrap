import SelfNormalized.Section821LipTransfer
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {B M κ U s t r L V η:ℝ}
open SelfNormalized.WildCube (curve reference_level curve_mono)
open SelfNormalized.EmpiricalCube (factorRadius)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
open WildWinnerShift (likelihood translated_mass)

open SelfNormalized.WildCube (Parameters Data fitted wildCDF signedError)
open SelfNormalized.Experiments (maximum uniformError wildSingle)
open SelfNormalized.Specification (projectedGap)
open Moving (edge dim_eq)
variable {ν:ProbabilityMeasure ℝ} {β u γ a c Q G C K W N d:ℝ}
  {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ} {H T:Table p}
set_option maxHeartbeats 4400000

/-- No sample-dependent choice of threshold or coefficient is made in
this distribution function. The correction is a sum over the same rows
as the studentized maximum. -/
def shiftedCDF (n:ℕ) [NeZero p] (P:ProbabilityMeasure (Vec p)) (H:Table p) (a s:ℝ) :=
  (sample P n).real {x|maximum .absolute x+a*contraction H (gramDiff P x)≤s}

theorem shifted_discrepancy [NeZero p] (n:ℕ) (ν:ProbabilityMeasure ℝ)
    (P:ProbabilityMeasure (Vec p)) (H:Table p) (b a s:ℝ):
    |signedError ν n P a - (shiftedCDF n P H b s - a)| ≤
      (sample P n).real (shiftsDecision ν P H b a s):=by
  let X:Set (Rows n p):={x|maximum .absolute x ≤ fitted ν a x}
  let Y:Set (Rows n p):={x|maximum .absolute x+b*contraction H (gramDiff P x)≤s}
  let Z:Set (Rows n p):=shiftsDecision ν P H b a s
  have xy:X⊆Y∪Z:=by
    intro x hx
    by_cases hy:x∈Y
    · exact Or.inl hy
    exact Or.inr (Or.inl ⟨hx,lt_of_not_ge hy⟩)
  have yx:Y⊆X∪Z:=by
    intro x hy
    by_cases hx:x∈X
    · exact Or.inl hx
    exact Or.inr (Or.inr ⟨lt_of_not_ge hx,hy⟩)
  have b₁:=(measureReal_mono (μ:=sample P n) xy).trans (measureReal_union_le ..)
  have b₂:=(measureReal_mono (μ:=sample P n) yx).trans (measureReal_union_le ..)
  change |(sample P n).real X-a-((sample P n).real Y-a)|≤(sample P n).real Z
  exact abs_le.mpr ⟨by linarith only [b₂],by linarith only [b₁]⟩

/-- The fitted coverage error and the signed deterministic shift error
differ by at most a cubic rate. -/
theorem shifted_error (h:Parameters ν B η β M κ U u γ):
    ∃L:ℝ,0<L ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    |signedError ν n P (curve A s) -
      (shiftedCDF n P (priceTable n P A univ s) (1/cubeDerivative P A s) s - curve A s)| ≤
        L*(logSize n p^3/n):=by
  obtain ⟨L,c,lp,_,transfer⟩:=shift_transfer h
  exact ⟨L,lp,fun n p _ _ P A data fac s sc=>
    (shifted_discrepancy ..).trans (transfer n p P A data fac s sc).2⟩

/-- The only extra hypothesis here concerns the original row law.
It contains no fitted probabilities, random quantiles or multipliers. -/
def shiftedBound (M κ U u γ η:ℝ):Prop:=
  ∃C S:ℝ,0<C ∧ 0<S ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data S M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    |shiftedCDF n P (priceTable n P A univ s) (1/cubeDerivative P A s) s - curve A s| ≤
      C*(logSize n p^3/n)

theorem coverage_of_shifted (h:Parameters ν B η β M κ U u γ)
    (signed:shiftedBound M κ U u γ η):
    ∃C S:ℝ,0<C ∧ 0<S ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data S M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*(logSize n p^3/n):=by
  obtain ⟨L,lp,transfer⟩:=shifted_error h
  obtain ⟨C,S,cp,sp,bound⟩:=signed
  refine ⟨L+C,max 1 S,by positivity,sp.trans_le (le_max_right ..),?_⟩
  intro n p _ _ P A data fac
  apply (SelfNormalized.WildCube.uniform_iff h.eta_pos h.eta_lt P).mpr
  intro a ha
  let s:=factorRadius A a
  have hit:curve A s=a:=reference_level P A data.std fac h.eta_pos ha
  have sc:curve A s∈Icc η (1-η):=by rw [hit];exact ha
  have x:=transfer n p P A (data.restrict (le_max_left ..)) fac s sc
  have y:=bound n p P A (data.restrict (le_max_right ..)) fac s sc
  rw [←hit,add_mul]
  linarith only [x,y,abs_sub_abs_le_abs_sub (signedError ν n P (curve A s))
    (shiftedCDF n P (priceTable n P A univ s) (1/cubeDerivative P A s) s - curve A s)]

/-- Conversely, the cubic coverage claim entails the same signed bound.
This equivalence concerns uniform estimates with unspecified constants. -/
theorem coverage_iff_shifted (h:Parameters ν B η β M κ U u γ):
    (∃C S:ℝ,0<C ∧ 0<S ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data S M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*(logSize n p^3/n)) ↔
    shiftedBound M κ U u γ η:=by
  refine ⟨?_,coverage_of_shifted h⟩
  rintro ⟨C,S,cp,sp,bound⟩
  obtain ⟨L,lp,transfer⟩:=shifted_error h
  refine ⟨L+C,max 1 S,by positivity,sp.trans_le (le_max_right ..),?_⟩
  intro n p _ _ P A data fac s sc
  have x:=transfer n p P A (data.restrict (le_max_left ..)) fac s sc
  have y:=(SelfNormalized.WildCube.uniform_iff h.eta_pos h.eta_lt P).mp
    (bound n p P A (data.restrict (le_max_right ..)) fac) _ sc
  rw [add_mul]
  linarith only [x,y,abs_sub_abs_le_abs_sub
    (shiftedCDF n P (priceTable n P A univ s) (1/cubeDerivative P A s) s - curve A s)
    (signedError ν n P (curve A s)),abs_sub_comm (signedError ν n P (curve A s))
      (shiftedCDF n P (priceTable n P A univ s) (1/cubeDerivative P A s) s - curve A s)]

end OrdinaryWildThreeHalves.EvenFit
