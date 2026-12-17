import SelfNormalized.Section818Gram
import SelfNormalized.Section818Unconditional
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open Scatter
open SelfNormalized.WildCube (reference_level curve_mono wildCDF_mono fitted signedError)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.WildCube.Observed.Calibration (Active calibration inactive_cdf)
variable {η β u γ Z z V Y J:ℝ}
def quadraticWidth (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (c s Z z V Y J:ℝ) (x:Rows n p) :=
  allWidth n P A s Z 1 x + (allWidth n P A s z V x + Y*rate n p^2) +
  J * (fraction c x + rate n p^2)

theorem quadratic_mean (h:Parameters ν B η β M κ U u γ) (cp:0<c) (cu:c≤1/8)
    (Zn:0≤Z) (zn:0≤z) (V:ℝ) (yn:0≤Y) (jn:0≤J):
    ∃K:ℝ,0<K ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    Charge (sample P n) (quadraticWidth P A c s Z z V Y J) (K * (logSize n p^3/n)):=by
  obtain ⟨C,cc,ww⟩:=mean_all h Zn 1
  obtain ⟨D,dd,zz⟩:=mean_all h zn V
  have mn:=h.moment
  have dn:0≤deletionConstant M c:=by unfold deletionConstant;positivity
  refine ⟨C+(D+Y)+J*((1+deletionConstant M c)+1),by positivity,?_⟩
  intro n p _ _ P A data fac s cent
  have b:=ww n p P A data fac s cent
  have e:=zz n p P A data fac s cent
  have g:=Move.design data
  have f:=fraction_charge (n:=n) cp cu h.moment P (fun j=>⟨(g.1 j).2.2.1,(g.1 j).2.2.2⟩)
  have r:Charge (sample P n) (fun _=>rate n p^2) (rate n p^2):=
    ⟨measurable_const,fun _=>sq_nonneg _,integrable_const _,by simp⟩
  have a:=(b.add (e.add (r.mul yn))).add ((f.add r).mul jn)
  rw [←rate_squared]
  convert a using 1
  ring

end OrdinaryWildThreeHalves.EvenFit
