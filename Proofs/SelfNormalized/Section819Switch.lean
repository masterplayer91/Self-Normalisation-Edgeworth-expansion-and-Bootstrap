import SelfNormalized.Section818Projected
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

/-- Symmetric difference of the two actual decisions. -/
def changed [NeZero p] (ν:ProbabilityMeasure ℝ) (a s:ℝ):Set (Rows n p):=
   {x| (s<maximum .absolute x ∧ maximum .absolute x≤fitted ν a x) ∨
       (fitted ν a x<maximum .absolute x ∧ maximum .absolute x≤s)}

theorem switch_at_max [NeZero n] [NeZero p] (ac:(ν:Measure ℝ)≪volume)
    (A:Matrix (Fin p) (Fin p) ℝ) {a s:ℝ} (ap:0<a) (au:a<1) (hit:curve A s=a)
    (x:Rows n p) (bad:x∈changed ν a s) (mp:0<maximum .absolute x):
    |curve A (maximum .absolute x)-a| ≤ |wildCDF ν (maximum .absolute x) x-curve A (maximum .absolute x)|:=by
  have d:=fitted_directions ac ap au x mp
  rcases bad with ⟨l,h⟩|⟨l,h⟩
  · have g:=hit.ge.trans (curve_mono A l.le)
    rw [abs_of_nonneg (sub_nonneg.mpr g),abs_of_nonpos (sub_nonpos.mpr ((d.1 h).trans g))]
    linarith only [d.1 h]
  · have g:=(curve_mono A h).trans_eq hit
    rw [abs_of_nonpos (sub_nonpos.mpr g),abs_of_nonneg (sub_nonneg.mpr (g.trans (d.2 l)))]
    linarith only [d.2 l]

theorem switch_near [NeZero p]
    {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ} {a s d:ℝ}
    (std:SelfNormalized.Specification.standardRows P)
    (fac:∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (ep:0<η) (ha:a∈Icc η (1-η)) (hit:curve A s=a)
    (dp:0<d) (du:d≤η/2) (x:Rows n p) (bad:x∈changed ν a s)
    (f:∀ t:ℝ, |curve A t-a|≤d → 0<t ∧ |wildCDF ν t x-curve A t| < d):
    |curve A (maximum .absolute x)-a|≤d:=by
  let l:=factorRadius A (a-d)
  let r:=factorRadius A (a+d)
  have lo:curve A l=a-d:=reference_level P A std fac (half_pos ep)
    ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have hi:curve A r=a+d:=reference_level P A std fac (half_pos ep)
    ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have fl:=f l (by rw [lo];exact abs_le.mpr ⟨by linarith,by linarith⟩)
  have fr:=f r (by rw [hi];exact abs_le.mpr ⟨by linarith,by linarith⟩)
  have ap:=ep.trans_le ha.1
  have au:a<1:=by linarith only [ha.2,ep]
  have b:=SelfNormalized.WildCube.cutoff_bracket ν x
    (show wildCDF ν l x<a by linarith only [(abs_lt.mp fl.2).2,lo])
    (show a≤wildCDF ν r x by linarith only [(abs_lt.mp fr.2).1,hi])
  rcases bad with ⟨z,y⟩|⟨z,y⟩
  · exact abs_le.mpr ⟨by linarith only [curve_mono A z.le,hit,dp],
      by linarith only [curve_mono A (y.trans b.2),hi]⟩
  · exact abs_le.mpr ⟨by linarith only [curve_mono A (b.1.trans z.le),lo],
      by linarith only [curve_mono A y,hit,dp]⟩

end OrdinaryWildThreeHalves.EvenFit
