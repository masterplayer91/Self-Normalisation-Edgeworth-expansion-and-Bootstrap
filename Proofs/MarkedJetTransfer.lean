import RetainedChartJets
open Real Set Filter MeasureTheory
open scoped Topology BigOperators Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Specification Experiments CubeTensorMoments
set_option maxRecDepth 1600
set_option maxHeartbeats 500000

theorem triple_section_cont : Continuous (fun w:ℝ×ℝ×ℝ=>![w.1,w.2.1,w.2.2]):=by
  apply continuous_pi;intro i;fin_cases i <;> first | exact continuous_fst | exact continuous_fst.comp continuous_snd | exact continuous_snd.comp continuous_snd

theorem triple_jet_congr (i j k:ℕ){f g:(Fin 3→ℝ)→ℝ}(fg:f=ᶠ[𝓝 0]g):
    thirdMixedJet i j k (fun x y z=>f ![x,y,z])=thirdMixedJet i j k (fun x y z=>g ![x,y,z]):=by
  let P:=fun w:ℝ×ℝ×ℝ=>![w.1,w.2.1,w.2.2]
  have cont:Continuous P:=triple_section_cont
  have zer:P 0=0:=by ext j;fin_cases j <;>rfl
  have axis:Tendsto (fun x:ℝ=>P (x,0,0)) (𝓝 0) (𝓝 0):=by
    have u:Continuous (fun x:ℝ=>P (x,0,0)):=cont.comp (continuous_id.prodMk continuous_const)
    have t:Tendsto (fun x:ℝ=>P (x,0,0)) (𝓝 0) (𝓝 (P 0)):=u.continuousAt.tendsto
    rwa [zer] at t
  unfold thirdMixedJet;apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [axis.eventually fg.eventually_nhds] with x hx
  have mid:Tendsto (fun y:ℝ=>P (x,y,0)) (𝓝 0) (𝓝 (P (x,0,0))):=(cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousAt.tendsto
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [mid.eventually hx.eventually_nhds] with y hy
  have line:Tendsto (fun z:ℝ=>P (x,y,z)) (𝓝 0) (𝓝 (P (x,y,0))):=(cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousAt.tendsto
  exact (show (fun z=>f ![x,y,z])=ᶠ[𝓝 0]fun z=>g ![x,y,z] from line.eventually hy).iteratedDeriv_eq k

theorem scaled_odd_three (i j k:ℕ)(od:Odd (i+j+k)){f g:(Fin 3→ℝ)→ℝ}(fg:f=ᶠ[𝓝 0]g)
    (even:∀u,g (-u)=g u)(c:Fin 3→ℝ):
    thirdMixedJet i j k (fun x y z=>f ![c 0*x,c 1*y,c 2*z])=0:=by
  let S:=fun u:Fin 3→ℝ=>fun l=>c l*u l
  have so:S 0=0:=by ext;simp [S]
  have ct:Continuous S:=continuous_pi (fun l=>continuous_const.mul (continuous_apply l))
  have tr:Tendsto S (𝓝 0) (𝓝 0):=by simpa only [so] using ((ct.continuousAt (x:=0)).tendsto)
  have ve(a b d:ℝ):S ![a,b,d]=![c 0*a,c 1*b,c 2*d]:=by ext i;fin_cases i <;>rfl
  have h:=triple_jet_congr i j k (f:=fun w=>f (S w)) (g:=fun w=>g (S w)) (tr.eventually fg)
  simp_rw [ve] at h;rw [h]
  apply third_odd_jet _ _ _ _ _ od
  intro x y z
  have flip:-(![c 0*x,c 1*y,c 2*z]:Fin 3→ℝ)=![c 0*(-x),c 1*(-y),c 2*(-z)]:=by
    ext l;fin_cases l <;> simp
  rw [←flip,even]

theorem pair_section_cont : Continuous (fun w:ℝ×ℝ=>![w.1,w.2]):=by
  apply continuous_pi;intro i;fin_cases i <;> first | exact continuous_fst | exact continuous_snd

theorem actual_pair_jet {p:ℕ}(i j:ℕ){f:(Fin 2→ℝ)→ℝ}(d e z:ℝ)(R H:Entries p)(q:Entries p×ℝ→ℝ)
    (a C:ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)(v w:RawRow p)
    (fg:f=ᶠ[𝓝 0]retainedOrdinate z R H q a C k0 k g ![v,w])
    (sm:ContDiffAt ℝ (i+j:ℕ) (fun x:RowPlane=>f ![x.1,x.2]) 0):
    rowCoefficient i j (fun x:RowPlane=>f ![d*x.1,e*x.2])=
      d^i*e^j*paramRows i j (referenceOrdinate 2 R H q a C k0 k g) (z,v,w):=by
  have zer:(![(0:ℝ),0]:Fin 2→ℝ)=0:=by ext l;fin_cases l <;>rfl
  have tr:Tendsto (fun x:RowPlane=>![x.1,x.2]) (𝓝 0) (𝓝 0):=by rw [←zer];exact pair_section_cont.continuousAt.tendsto
  have eq:=coefficient_congr (f:=fun x:RowPlane=>f ![x.1,x.2]) (g:=fun x=>retainedOrdinate z R H q a C k0 k g ![v,w] ![x.1,x.2]) i j (tr.eventually fg)
  simp_rw [retained_pair_chart] at eq
  exact (coefficient_rescale i j _ sm d e).trans (congrArg (fun t=>d^i*e^j*t) eq)

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.actual_pair_jet
#print axioms SelfNormalized.CubeDensityChart.scaled_odd_three
