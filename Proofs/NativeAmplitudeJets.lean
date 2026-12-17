import SmallAmplitudeAxes
open Real Set MeasureTheory Finset Matrix Filter
open scoped BigOperators Classical Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalOrdinary EmpiricalGaussian EmpiricalCube EmpiricalReservoir EmpiricalCalibration GaussianReference BootstrapInterpolation
open PolynomialBandShift (Frame)
set_option maxHeartbeats 650000
set_option maxRecDepth 1600

def branchField {p k m:ℕ}(F:Frame p k 4)(A:Mat p)(Z:Fin m→Vec p×Vec p)(b:Fin m→Bool)(f:EV k→ℝ)(u:Fin m→ℝ):ℝ:=
  f (∑l,packedBranch F (A*A.transpose) (u l) (Z l).1 (A.mulVec (Z l).2) (b l))

theorem branch_field_smooth {p k m:ℕ}(F:Frame p k 4)(A:Mat p)(Z:Fin m→Vec p×Vec p)(b:Fin m→Bool)(r:ℕ){f:EV k→ℝ}
    (sf:ContDiff ℝ r f):ContDiff ℝ r (branchField F A Z b f):=by
  apply sf.comp
  simp_rw [packed_branch_curve,rowCurve]
  apply ContDiff.sum;intro l _
  apply ContDiff.sum;intro i _
  exact ((contDiff_apply ℝ ℝ l).pow (i.val+1)).smul contDiff_const

def rowApp {p k:ℕ}(F:Frame p k 4)(A:Mat p)(z:Vec p×Vec p)(b:Bool):RowShape (EV k):=normalizedBranch F A z b
def rowClock {p k:ℕ}(F:Frame p k 4)(h:ℝ)(z:Vec p×Vec p):ℝ:=h*branchWeight F z

theorem clock_branch {p k:ℕ}(F:Frame p k 4)(A:Mat p)(z:Vec p×Vec p)(b:Bool)(h t:ℝ):
    rowCurve (rowApp F A z b) (rowClock F h z*t)=packedBranch F (A*A.transpose) (h*t) z.1 (A.mulVec z.2) b:=by
  rw [weighted_branch_curve];congr 1;unfold rowClock;ring

theorem one_lift_to_field {p k:ℕ}(F:Frame p k 4)(A:Mat p)(h:ℝ)(Z:Fin 1→Vec p×Vec p)(b:Fin 1→Bool)(f:EV k→ℝ):
    rowPlanePath (liftedAmplitude (rowApp F A (Z 0) (b 0)) (rowClock F h (Z 0)) f) ((0:EV k),(0:ℝ)) ((0:EV k),rowClock F h (Z 0)) 0=ᶠ[𝓝 0]
    (fun t:RowPlane=>branchField F A Z b f ![h*t.1]):=by
  filter_upwards [one_lift_germ (rowApp F A (Z 0) (b 0)) (rowClock F h (Z 0)) f] with t ht
  simpa only [branchField,Fin.sum_univ_one,Matrix.cons_val_zero,clock_branch] using ht

theorem pair_lift_to_field {p k:ℕ}(F:Frame p k 4)(A:Mat p)(h:ℝ)(Z:Fin 2→Vec p×Vec p)(b:Fin 2→Bool)(f:EV k→ℝ):
    let T:=fun i=>rowApp F A (Z i) (b i)
    let w:=fun i=>rowClock F h (Z i)
    rowPlanePath (twoAmplitudeLift (T 0) (T 1) (w 0) (w 1) f) (origin₂ 0) (ax₂₁ (w 0)) (ax₂₂ (w 1))=ᶠ[𝓝 0]
      (fun t:RowPlane=>branchField F A Z b f ![h*t.1,h*t.2]):=by
  intro T w
  filter_upwards [pair_lift_germ (T 0) (T 1) (w 0) (w 1) f] with t ht
  simpa only [branchField,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,T,w,clock_branch] using ht

theorem triple_lift_to_field {p k:ℕ}(F:Frame p k 4)(A:Mat p)(h:ℝ)(Z:Fin 3→Vec p×Vec p)(b:Fin 3→Bool)(f:EV k→ℝ):
    let T:=fun i=>rowApp F A (Z i) (b i)
    let w:=fun i=>rowClock F h (Z i)
    (fun t:Fin 3→ℝ=>threeAmplitudeLift (T 0) (T 1) (T 2) (w 0) (w 1) (w 2) f
        (axisPoint (origin₃ 0) (ax₃₁ (w 0)) (ax₃₂ (w 1)) (ax₃₃ (w 2)) (t 0) (t 1) (t 2)))=ᶠ[𝓝 0]
      (fun t=>branchField F A Z b f (fun i=>h*t i)):=by
  intro T w
  filter_upwards [triple_lift_germ (T 0) (T 1) (T 2) (w 0) (w 1) (w 2) f] with t ht
  simpa only [branchField,Fin.sum_univ_three,T,w,clock_branch,add_assoc] using ht

theorem actual_triple_odd {p k:ℕ}(F:Frame p k 4)(A:Mat p)(h:ℝ)(Z:Fin 3→Vec p×Vec p)(b:Fin 3→Bool){f:EV k→ℝ}
    (sf:ContDiff ℝ 10 f)(G:(Fin 3→ℝ)→ℝ)(eq:branchField F A Z b f=ᶠ[𝓝 0]G)(even:∀u,G (-u)=G u):
    let T:=fun i=>rowApp F A (Z i) (b i)
    let w:=fun i=>rowClock F h (Z i)
    physicalJet (threeAmplitudeLift (T 0) (T 1) (T 2) (w 0) (w 1) (w 2) f)
      (origin₃ 0) (ax₃₁ (w 0)) (ax₃₂ (w 1)) (ax₃₃ (w 2)) 3 3 3 0 0 0=0:=by
  intro T w
  let S:=threeAmplitudeLift (T 0) (T 1) (T 2) (w 0) (w 1) (w 2) f
  have sc:ContDiff ℝ 10 S:=lifted_contDiff _ _ (lifted_contDiff _ _ (lifted_contDiff _ _ sf))
  rw [physical_333 sc]
  let J:=(fun t:Fin 3→ℝ=>S (axisPoint (origin₃ 0) (ax₃₁ (w 0)) (ax₃₂ (w 1)) (ax₃₃ (w 2)) (t 0) (t 1) (t 2)))
  have a:J=ᶠ[𝓝 0](fun t=>branchField F A Z b f (fun i=>h*t i)):=triple_lift_to_field ..
  have p(x y z:ℝ):(fun i=>h*(![x,y,z]:Fin 3→ℝ) i)=![h*x,h*y,h*z]:=by ext i;fin_cases i <;>rfl
  have j:=triple_jet_congr 3 3 3 a
  simp_rw [p] at j
  exact j.trans (scaled_odd_three 3 3 3 (by decide) eq even (fun _=>h))
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.actual_triple_odd
