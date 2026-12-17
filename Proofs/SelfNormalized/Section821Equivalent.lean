import SelfNormalized.Section821FlatError
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {a G s η γ:ℝ} {H:Table p} {F:Matrix (Fin p) (Fin p) ℝ}

open SelfNormalized.WildCube (Parameters Data)
variable {ν:ProbabilityMeasure ℝ} {B c t Q z β:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.Experiments (maximum_le_iff)
variable {r l:ℝ}

open SelfNormalized.WildCube (signedError reference_level)
open SelfNormalized.Experiments (wildSingle uniformError)
open SelfNormalized.EmpiricalCube (factorRadius)

def linearBound (M κ U u γ η:ℝ):Prop:=
  ∃C S:ℝ,0<C ∧ 0<S ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data S M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    |linearCDF n P A s - curve A s| ≤
      C*(logSize n p^3/n)

theorem coverage_of_linear (h:Parameters ν B η β M κ U u γ)
    (signed:linearBound M κ U u γ η):
    ∃C S:ℝ,0<C ∧ 0<S ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data S M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*(logSize n p^3/n):=by
  obtain ⟨L,lp,transfer⟩:=linear_error h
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
    (linearCDF n P A s - curve A s)]

/-- Conversely, the cubic coverage claim entails the same signed bound.
This equivalence concerns uniform estimates with unspecified constants. -/
theorem coverage_iff_linear_factor (h:Parameters ν B η β M κ U u γ):
    (∃C S:ℝ,0<C ∧ 0<S ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data S M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*(logSize n p^3/n)) ↔
    linearBound M κ U u γ η:=by
  refine ⟨?_,coverage_of_linear h⟩
  rintro ⟨C,S,cp,sp,bound⟩
  obtain ⟨L,lp,transfer⟩:=linear_error h
  refine ⟨L+C,max 1 S,by positivity,sp.trans_le (le_max_right ..),?_⟩
  intro n p _ _ P A data fac s sc
  have x:=transfer n p P A (data.restrict (le_max_left ..)) fac s sc
  have y:=(SelfNormalized.WildCube.uniform_iff h.eta_pos h.eta_lt P).mp
    (bound n p P A (data.restrict (le_max_right ..)) fac) _ sc
  rw [add_mul]
  linarith only [x,y,abs_sub_abs_le_abs_sub
    (linearCDF n P A s - curve A s)
    (signedError ν n P (curve A s)),abs_sub_comm (signedError ν n P (curve A s))
      (linearCDF n P A s - curve A s)]

theorem cubic_iff_linear (h:Parameters ν B η β M κ U u γ):
    (∃C S:ℝ,0<C ∧ 0<S ∧
      ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p)),
      Data S M κ U u γ n P →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*(logSize n p^3/n)) ↔
    linearBound M κ U u γ η:=by
  rw [←coverage_iff_linear_factor h]
  constructor
  · rintro ⟨C,S,cp,sp,g⟩
    exact ⟨C,S,cp,sp,fun n p _ _ P _ data _=>g n p P data⟩
  rintro ⟨C,S,cp,sp,g⟩
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ P data
  obtain ⟨A,fac⟩:=SelfNormalized.Manuscript.exists_gaussian_factor P h.lower.le data.spectrum
  exact g n p P A data fac


end OrdinaryWildThreeHalves.EvenFit.Moving
