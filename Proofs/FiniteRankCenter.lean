import UniformIntegratedResponse
import NativeAmplitudeBudget
open Real Set Filter MeasureTheory Finset Matrix
open scoped Topology BigOperators Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalOrdinary EmpiricalGaussian EmpiricalCalibration EmpiricalReservoir GaussianReference BootstrapInterpolation
set_option maxHeartbeats 600000
set_option maxRecDepth 1600

/-- Include each signed single- and double-deletion coefficient at its exact
finite-n binomial weight; the sole three-deletion candidate vanishes by parity. -/
def finiteRankCenter {p:ℕ}{Ω:Type*}[MeasurableSpace Ω](D:ℕ→PathDomain p→ℝ)(μ:Measure Ω)(X Y:Ω→Vec p)
    (R:Entries p)(z t:ℝ):ℝ:=
  D 0 (((z,0),0),0)+z*(∫w,fourthRemainder (D 1) R 0 z (X w) (Y w) ∂μ)+
    t*(∫w,pairedRemainder (D 2) R 0 z (X w.1) (X w.2) (Y w.1) (Y w.2) ∂μ.prod μ)

theorem fourth_remove {p:ℕ}(D:PathDomain p→ℝ)(R:Entries p)(k:Fourth p)(z:ℝ)(x s:Vec p):
    fourthRemainder D R k z x s=fourthRemainder D R 0 z x s-CubeTensorMoments.lin (k R) (mark 4 x):=by
  simp [fourthRemainder,upperMark,CubeTensorMoments.lin];ring

theorem pair_remove {p:ℕ}(D:PathDomain p→ℝ)(R:Entries p)(g:Paired p)(z:ℝ)(x y s t:Vec p):
    pairedRemainder D R g z x y s t=pairedRemainder D R 0 z x y s t-
      (bil (g R) (mark 3 x) (mark 3 y)+bil (g R) (mark 3 y) (mark 3 x)):=by
  simp [pairedRemainder,upperMark,CubeTensorMoments.bil];ring

theorem coefficient_subtract (i j:ℕ){f g:RowPlane→ℝ}(sf:ContDiffAt ℝ (i+j:ℕ) f 0)(sg:ContDiffAt ℝ (i+j:ℕ) g 0):
    rowCoefficient i j (fun y=>f y-g y)=rowCoefficient i j f-rowCoefficient i j g:=by
  obtain ⟨F,fs,fe⟩:=global_germ sf
  obtain ⟨G,gs,ge⟩:=global_germ sg
  have sF:=coefficient_congr i j fe;have sG:=coefficient_congr i j ge
  have id:(fun y=>F y-G y)=ᶠ[𝓝 0](fun y=>f y-g y):=fe.sub ge
  rw [←coefficient_congr i j id,←sF,←sG]
  have fs₁:ContDiff ℝ (i+j:ℕ) (fun y=>F y-G y):=fs.sub gs
  have add:=coefficient_add i j fs₁ gs
  have eq:(fun y:RowPlane=>F y-G y+G y)=F:=by funext y;ring
  change rowCoefficient i j (fun y=>F y-G y+G y)=_ at add
  rw [eq] at add;linarith

theorem param_subtract {p:ℕ}(i j:ℕ)(F G:PathDomain p→ℝ)(v:ℝ×PairRow p)
    (sf:ContDiffAt ℝ (i+j:ℕ) (fun w:RowPlane=>F ((v,w.1),w.2)) 0)
    (sg:ContDiffAt ℝ (i+j:ℕ) (fun w:RowPlane=>G ((v,w.1),w.2)) 0):
    paramRows i j (fun y=>F y-G y) v=paramRows i j F v-paramRows i j G v:=coefficient_subtract i j sf sg

theorem fourth_center_sub {p:ℕ}(F G:PathDomain p→ℝ)(R:Entries p)(z:ℝ)(x s:Vec p)
    (pj:∀b,paramRows 4 0 (fun w=>F w-G w) (z,chosenRow R x s b,chosenRow R 0 0 false)=
      paramRows 4 0 F (z,chosenRow R x s b,chosenRow R 0 0 false)-paramRows 4 0 G (z,chosenRow R x s b,chosenRow R 0 0 false)):
    fourthRemainder (fun w=>F w-G w) R 0 z x s=fourthRemainder F R 0 z x s-fourthRemainder G R 0 z x s:=by
  simp [fourthRemainder,pj,CubeTensorMoments.lin];ring

theorem pair_center_sub {p:ℕ}(F G:PathDomain p→ℝ)(R:Entries p)(z:ℝ)(x y s t:Vec p)
    (pj:∀b e,paramRows 3 3 (fun w=>F w-G w) (z,chosenRow R x s b,chosenRow R y t e)=
      paramRows 3 3 F (z,chosenRow R x s b,chosenRow R y t e)-paramRows 3 3 G (z,chosenRow R x s b,chosenRow R y t e)):
    pairedRemainder (fun w=>F w-G w) R 0 z x y s t=pairedRemainder F R 0 z x y s t-pairedRemainder G R 0 z x y s t:=by
  simp [pairedRemainder,pj,CubeTensorMoments.bil];ring

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.coefficient_subtract
