import SelfNormalized.Section821LipError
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

/-- The symmetric difference of the two fitted decisions on the very
same data. No coupling of the two multiplier laws is needed. -/
def lawDifference [NeZero p] (ν μ:ProbabilityMeasure ℝ) (a:ℝ):Set (Rows n p):=
  {x | ¬(wildSingle ν .absolute x a ↔ wildSingle μ .absolute x a)}

theorem difference_subset [NeZero p] (ν μ:ProbabilityMeasure ℝ)
    (P:ProbabilityMeasure (Vec p)) (H:Table p) (b a s:ℝ):
    lawDifference (n:=n) ν μ a ⊆
      shiftsDecision ν P H b a s ∪ shiftsDecision μ P H b a s:=by
  intro x hx
  let m:=maximum .absolute x
  let t:=m+b*contraction H (gramDiff P x)
  change ¬ (m≤fitted ν a x ↔ m≤fitted μ a x) at hx
  change ((m≤fitted ν a x ∧ s<t) ∨ (fitted ν a x<m ∧ t≤s)) ∨
    ((m≤fitted μ a x ∧ s<t) ∨ (fitted μ a x<m ∧ t≤s))
  simp only [←not_le]
  tauto

theorem difference_error [NeZero p] (n:ℕ) (ν μ:ProbabilityMeasure ℝ)
    (P:ProbabilityMeasure (Vec p)) (a:ℝ):
    |signedError ν n P a - signedError μ n P a| ≤
      (sample P n).real (lawDifference ν μ a):=by
  let X:Set (Rows n p):={x|wildSingle ν .absolute x a}
  let Y:Set (Rows n p):={x|wildSingle μ .absolute x a}
  let Z:Set (Rows n p):=lawDifference ν μ a
  have xy:X⊆Y∪Z:=by
    intro x hx
    by_cases hy:x∈Y
    · exact Or.inl hy
    exact Or.inr fun e=>hy (e.mp hx)
  have yx:Y⊆X∪Z:=by
    intro x hy
    by_cases hx:x∈X
    · exact Or.inl hx
    exact Or.inr fun e=>hx (e.mpr hy)
  have b₁:=(measureReal_mono (μ:=sample P n) xy).trans (measureReal_union_le ..)
  have b₂:=(measureReal_mono (μ:=sample P n) yx).trans (measureReal_union_le ..)
  change |(sample P n).real X-a-((sample P n).real Y-a)|≤(sample P n).real Z
  exact abs_le.mpr ⟨by linarith only [b₂],by linarith only [b₁]⟩

/-- Changing between two fixed matching multiplier laws has cubic
decision cost, uniformly over the row laws and central levels. The
support bounds of the two multiplier laws can differ. -/
theorem matching_decisions {μ:ProbabilityMeasure ℝ} {B':ℝ}
    (w₁:SelfNormalized.Specification.matching ν B)
    (w₂:SelfNormalized.Specification.matching μ B')
    (ep:0<η) (eu:η<1/2) (mn:0≤M) (kp:0<κ) (ku:κ≤U)
    (up:0<u) (gl:0≤γ) (gu:γ<1):
    ∃L:ℝ,0<L ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p)),
      Data 1 M κ U u γ n P →
      ∀a∈Icc η (1-η),
      (sample P n).real (lawDifference ν μ a) ≤ L*(logSize n p^3/n) ∧
      |signedError ν n P a-signedError μ n P a| ≤ L*(logSize n p^3/n):=by
  have h₁:Parameters ν B η (1/4) M κ U u γ:=
    ⟨w₁,ep,eu,by norm_num,by norm_num,mn,kp,ku,up,gl,gu⟩
  have h₂:Parameters μ B' η (1/4) M κ U u γ:=
    ⟨w₂,ep,eu,by norm_num,by norm_num,mn,kp,ku,up,gl,gu⟩
  obtain ⟨C,_,cp,_,tr₁⟩:=shift_transfer h₁
  obtain ⟨D,_,dp,_,tr₂⟩:=shift_transfer h₂
  refine ⟨C+D,by positivity,?_⟩
  intro n p _ _ P data a ha
  obtain ⟨A,fac⟩:=SelfNormalized.Manuscript.exists_gaussian_factor P kp.le data.spectrum
  let s:=factorRadius A a
  have hit:curve A s=a:=reference_level P A data.std fac ep ha
  have sc:curve A s∈Icc η (1-η):=by rw [hit];exact ha
  have x:=(tr₁ n p P A data fac s sc).2
  have y:=(tr₂ n p P A data fac s sc).2
  rw [hit] at x y
  have d:=(measureReal_mono (μ:=sample P n) (difference_subset ν μ P
    (priceTable n P A univ s) (1/cubeDerivative P A s) a s)).trans
    ((measureReal_union_le ..).trans (add_le_add x y))
  rw [add_mul]
  exact ⟨d,(difference_error n ν μ P a).trans d⟩

/-- The Gaussian factor on the shifted-CDF side always exists for
each admissible law. No factor is required on the coverage side. -/
theorem cubic_iff_shifted (h:Parameters ν B η β M κ U u γ):
    (∃C S:ℝ,0<C ∧ 0<S ∧
      ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p)),
      Data S M κ U u γ n P →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*(logSize n p^3/n)) ↔
    shiftedBound M κ U u γ η:=by
  rw [←coverage_iff_shifted h]
  constructor
  · rintro ⟨C,S,cp,sp,g⟩
    exact ⟨C,S,cp,sp,fun n p _ _ P _ data _=>g n p P data⟩
  rintro ⟨C,S,cp,sp,g⟩
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ P data
  obtain ⟨A,fac⟩:=SelfNormalized.Manuscript.exists_gaussian_factor P h.lower.le data.spectrum
  exact g n p P A data fac

end OrdinaryWildThreeHalves.EvenFit
