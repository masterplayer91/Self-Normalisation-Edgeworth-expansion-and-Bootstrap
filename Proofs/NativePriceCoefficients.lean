import NativeAmplitudeJets
open Real Set MeasureTheory Finset Matrix Filter
open scoped BigOperators Classical Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalOrdinary EmpiricalGaussian EmpiricalCube EmpiricalReservoir EmpiricalCalibration GaussianReference BootstrapInterpolation
open PolynomialBandShift (Frame)
set_option maxHeartbeats 800000
set_option maxRecDepth 1600

theorem single_at_zero_y {p:ℕ}(z:ℝ)(R H:Entries p)(q:Entries p×ℝ→ℝ)(a C:ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)
    (v w:RawRow p)(s:ℝ):
    referenceOrdinate 1 R H q a C k0 k g (((z,(v,w)),s),0)=referenceOrdinate 1 R H q a C k0 k g (((z,(v,0)),s),0):=by
  unfold referenceOrdinate pathQ pathMean
  simp [totalMark,firstRow,secondRow,remainderScale]

theorem actual_one_price_coefficient {p k:ℕ}(F:Frame p k 4)(A:Mat p)(Z:Fin 1→Vec p×Vec p)(b:Fin 1→Bool)
    (h z:ℝ)(R H:Entries p)(q:Entries p×ℝ→ℝ)(a C:ℝ)(k0:Entries p→ℝ)(k4:Fourth p)(g:Paired p)
    (v w:RawRow p)(i:ℕ){f:EV k→ℝ}(sf:ContDiff ℝ i f)
    (fg:branchField F A Z b f=ᶠ[𝓝 0]retainedOrdinate z R H q a C k0 k4 g ![v]):
    rowCoefficient i 0 (rowPlanePath (liftedAmplitude (rowApp F A (Z 0) (b 0)) (rowClock F h (Z 0)) f)
        ((0:EV k),(0:ℝ)) ((0:EV k),rowClock F h (Z 0)) 0)=
      h^i*paramRows i 0 (referenceOrdinate 1 R H q a C k0 k4 g) (z,v,w):=by
  let fi:=branchField F A Z b f
  let fun₁:=fun x:RowPlane=>fi ![x.1]
  have sec:ContDiff ℝ i (fun x:RowPlane=>(![x.1]:Fin 1→ℝ)):=contDiff_pi.mpr (fun j=>by fin_cases j;exact contDiff_fst)
  have sn:ContDiffAt ℝ (i+0:ℕ) fun₁ 0:=((branch_field_smooth F A Z b i sf).comp sec).contDiffAt
  have coef:=coefficient_rescale i 0 fun₁ sn h 1
  have e₁:=coefficient_congr i 0 (one_lift_to_field F A h Z b f)
  have eq0:(![(0:ℝ)]:Fin 1→ℝ)=0:=by ext j;fin_cases j;rfl
  have tr:Tendsto (fun t:ℝ=>![t]) (𝓝 0) (𝓝 0):=by
    have ct:Continuous (fun t:ℝ=>(![t]:Fin 1→ℝ)):=continuous_pi (fun j=>by fin_cases j;exact continuous_id)
    simpa only [eq0] using (ct.continuousAt (x:=0)).tendsto
  have fe:(fun t:ℝ=>fi ![t])=ᶠ[𝓝 0](fun t=>retainedOrdinate z R H q a C k0 k4 g ![v] ![t]):=tr.eventually fg
  have ev:rowCoefficient i 0 fun₁=paramRows i 0 (referenceOrdinate 1 R H q a C k0 k4 g) (z,v,w):=by
    unfold rowCoefficient paramRows partialY fun₁
    simp only [iteratedDeriv_zero, Nat.factorial_zero,Nat.cast_one,mul_one]
    rw [fe.iteratedDeriv_eq i]
    change iteratedDeriv i _ 0 / _=iteratedDeriv i (fun t=>referenceOrdinate 1 R H q a C k0 k4 g (((z,(v,w)),t),0)) 0 / _
    simp_rw [retained_single_chart,single_at_zero_y z R H q a C k0 k4 g v w]
    simp
  have all:=e₁.trans coef
  rw [ev,one_pow,mul_one] at all;exact all

theorem actual_two_price_coefficient {p k:ℕ}(F:Frame p k 4)(A:Mat p)(Z:Fin 2→Vec p×Vec p)(b:Fin 2→Bool)
    (h z:ℝ)(R H:Entries p)(q:Entries p×ℝ→ℝ)(a C:ℝ)(k0:Entries p→ℝ)(k4:Fourth p)(g:Paired p)
    (v w:RawRow p)(i j:ℕ){f:EV k→ℝ}(sf:ContDiff ℝ (i+j:ℕ) f)
    (fg:branchField F A Z b f=ᶠ[𝓝 0]retainedOrdinate z R H q a C k0 k4 g ![v,w]):
    let T:=fun l=>rowApp F A (Z l) (b l)
    let u:=fun l=>rowClock F h (Z l)
    rowCoefficient i j (rowPlanePath (twoAmplitudeLift (T 0) (T 1) (u 0) (u 1) f) (origin₂ 0) (ax₂₁ (u 0)) (ax₂₂ (u 1)))=
        h^(i+j)*paramRows i j (referenceOrdinate 2 R H q a C k0 k4 g) (z,v,w):=by
  intro T u
  have sec:ContDiff ℝ (i+j:ℕ) (fun x:RowPlane=>(![x.1,x.2]:Fin 2→ℝ)):=contDiff_pi.mpr (fun l=>by fin_cases l <;> first | exact contDiff_fst | exact contDiff_snd)
  have ss:=((branch_field_smooth F A Z b (i+j) sf).comp sec).contDiffAt (x:=0)
  exact (coefficient_congr i j (pair_lift_to_field F A h Z b f)).trans (by
    simpa only [pow_add] using actual_pair_jet i j h h z R H q a C k0 k4 g v w fg ss)
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.actual_one_price_coefficient
#print axioms SelfNormalized.CubeDensityChart.actual_two_price_coefficient
