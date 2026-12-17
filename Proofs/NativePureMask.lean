import QuarticHybridContinuation
import TrueHybridContinuation
import MaskWeights
open MeasureTheory ProbabilityTheory Real Set Finset Function
open scoped BigOperators ENNReal Classical ContDiff
noncomputable section
namespace SelfNormalized.BootstrapInterpolation
open EmpiricalReservoir EmpiricalOrdinary.AnyBand OrdinaryCLT
variable {Ω E:Type}[MeasurableSpace Ω][NormedAddCommGroup E][NormedSpace ℝ E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E]

/-- A retained component smooths an entire iid block. Arbitrarily distributed
discarded rows enter as translations of the same test. The probability
charged for too few retained rows is independent of every parent moment. -/
theorem regular_pure_mask (P:Measure Ω)[IsProbabilityMeasure P] (Y:Ω→E)(ym:Measurable Y)
    (m r:ℕ)(A:Set E)(am:MeasurableSet A)(S:Set Ω)(sm:MeasurableSet S)
    {α H ε:ℝ}(ap:0≤α)(mass:α≤P.real S)(hp:0≤H)(ep:0≤ε)
    (ret:∀(I:Type)[Fintype I],α*(m:ℝ)/8 < (Fintype.card I:ℝ) →
      Fintype.card I≤m →
      ∃g:E→ℝ,(∀s,0≤g s ∧ g s≤1) ∧ ContDiff ℝ r g ∧
        (∀j≤r,∀s,‖iteratedFDeriv ℝ j g s‖≤H) ∧
        ∀s,|(Measure.pi (fun _:I=>(conditional P S).map Y)).real {v|s+∑i,v i∈A}-g s|≤ε) :
    let L := P.map Y
    letI : IsProbabilityMeasure L := isProbabilityMeasure_map ym.aemeasurable
    RegularApprox r (ε+exp (-(α*m)/8)) H
      ((step L)^[m] (indicatorTest A am)) := by
  intro L
  letI : IsProbabilityMeasure L := isProbabilityMeasure_map ym.aemeasurable
  letI : DecidableEq (Fin m) := Classical.decEq _
  let μ:=fun _:Fin m=>P
  let a:=fun _:Fin m=>true
  let w:=fun t:Fin m→Bool=>(weight μ (majorSet a S) t).toReal
  let ok:=fun t:Fin m→Bool=>0<w t ∧ α*(m:ℝ)/8 < (countM t:ℝ)
  let f:=indicatorTest A am
  let raw:=fun (t:Fin m→Bool)(s:E)=>∫z:Fin m→Ω,f.value (s+∑i,Y (z i)) ∂conditioned μ (majorSet a S) t
  letI(t:Fin m→Bool):IsProbabilityMeasure (conditioned μ (majorSet a S) t):=Measure.pi.instIsProbabilityMeasure _
  have fb(s:E):0≤f.value s ∧ f.value s≤1:=by
    change 0≤A.indicator (fun _=>1) s ∧ A.indicator (fun _=>1) s≤1
    by_cases v:s∈A <;> simp [v]
  have im(s:E):Measurable (fun z:Fin m→Ω=>s+∑i,Y (z i)):=by fun_prop
  have rb(t:Fin m→Bool)(s:E):0≤raw t s ∧ raw t s≤1:=by
    refine ⟨integral_nonneg (fun _=>(fb _).1),?_⟩
    calc _≤∫_z:Fin m→Ω,(1:ℝ) ∂conditioned μ (majorSet a S) t:=
           integral_mono (f.integrable_comp _ (im s)) (integrable_const _) (fun _=>(fb _).2)
         _=1:=by simp
  have leaf(t:Fin m→Bool)(ht:ok t): ∃g:E→ℝ,(∀s,0≤g s ∧ g s≤1) ∧ ContDiff ℝ r g ∧
       (∀s j,j≤r→‖iteratedFDeriv ℝ j g s‖≤H) ∧ ∀s,|raw t s-g s|≤ε:=by
    obtain ⟨g,gb,gd,gj,ge⟩:=ret (active t) (by rw [active_count];exact ht.2) (by simpa using Fintype.card_subtype_le (fun i:Fin m=>t i=true))
    let Q:Measure E:=(conditional P S).map Y
    letI:IsProbabilityMeasure Q:=isProbabilityMeasure_map ym.aemeasurable
    let V:=Measure.pi (fun _:active t=>Q)
    let D:=fun z:inactive t→Ω=>∑i,Y (z i)
    have dm:Measurable D:=by dsimp only [D];fun_prop
    let bg:=(background μ a t S).map D
    letI:IsProbabilityMeasure bg:=isProbabilityMeasure_map dm.aemeasurable
    let R:=fun s:E=>V.real {v|s+∑i,v i∈A}
    have rm:Measurable R:=by
      exact (measurable_measure_prodMk_left (show MeasurableSet {w:E×(active t→E)|w.1+∑i,w.2 i∈A} from
        (show Measurable (fun w:E×(active t→E)=>w.1+∑i,w.2 i) by fun_prop) am)).ennreal_toReal
    have ri(s):Integrable (fun y=>R (s+y)) bg:=(integrable_const (μ:=bg) (1:ℝ)).mono'
      (rm.comp (measurable_const.add measurable_id)).aestronglyMeasurable (ae_of_all _ (fun y=>by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0≤R (s+y) from measureReal_nonneg)] using
          (show R (s+y)≤1 from measureReal_le_one)))
    have gi(s):Integrable (fun y=>g (s+y)) bg:=(integrable_const (μ:=bg) (1:ℝ)).mono'
      (gd.continuous.measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable
      (ae_of_all _ (fun y=>by simpa only [Real.norm_eq_abs,abs_of_nonneg (gb _).1] using (gb (s+y)).2))
    have eq(s:E):raw t s=∫y,R (s+y) ∂bg:=by
      have nz:weight μ (majorSet a S) t≠0:=by intro z;have p:=ht.1;dsimp only [w] at p;rw [z] at p;norm_num at p
      dsimp only [bg]
      rw [integral_map (f:=fun y:E=>R (s+y)) dm.aemeasurable (rm.comp (measurable_const.add measurable_id)).aestronglyMeasurable]
      have h:=hybrid_frozen_sum μ P a t S (fun _ _=>rfl) nz (fun _=>Y) (fun _=>ym) Y ym 0
        (fun _ _ _=>by simp) f.value f.meas (C:=1) (fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (fb _).1];exact (fb z).2) s
      refine h.trans (integral_congr_ae (ae_of_all _ fun z=>?_))
      let U:=(fun v:active t→E=>s+D z+∑i,v i) ⁻¹' A
      have um:MeasurableSet U:=(show Measurable (fun v:active t→E=>s+D z+∑i,v i) by fun_prop) am
      change _ = V.real U
      rw [←integral_indicator_one um]
      apply integral_congr_ae;filter_upwards with v
      have e:(s+∑i:active t,v i)+(Fintype.card (active t)) • (0:E)+∑i:inactive t,Y (z i)=s+D z+∑i,v i:=by dsimp only [D];simp only [smul_zero,add_zero];abel
      rw [e];rfl
    have gs:=translate_average bg r H g gd gj
    refine ⟨fun s=>∫y,g (s+y) ∂bg,?_,gs.1,fun s j jr=>gs.2 j jr s,?_⟩
    · intro s;constructor
      · exact integral_nonneg (fun y=>(gb _).1)
      · simpa using integral_mono (gi s) (integrable_const (μ:=bg) (1:ℝ)) (fun y=>(gb (s+y)).2)
    · intro s;rw [eq,←integral_sub (ri s) (gi s)]
      simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using (norm_integral_le_of_norm_le_const
        (μ:=bg) (f:=fun y=>R (s+y)-g (s+y)) (C:=ε) (ae_of_all _ (fun y=>by rw [Real.norm_eq_abs];exact ge _)))
  let G:=fun t:Fin m→Bool=>if h:ok t then (leaf t h).choose else (fun _:E=>0)

  have cert:=mask_mixing w (fun t=>ENNReal.toReal_nonneg) (total_mask_mass μ _ (major_meas a sm)) ok r raw G H ε hp ep rb
      (fun t ht=>by simpa only [G,dif_pos ht] using (leaf t ht).choose_spec)
  let V:=fun s:E=>∑t,w t*(@ite ℝ (ok t) (Classical.propDecidable _) (G t s) 0)
  have many:(Fintype.card (Fin m):ℝ)≤2*(countM a:ℝ):=by simp [a,countM];linarith [Nat.cast_nonneg (α:=ℝ) m]
  have low:=majority_count μ P a S sm ap mass (fun _ _=>rfl) many
  simp only [Fintype.card_fin] at low
  have cost:(∑t,@ite ℝ (ok t) (Classical.propDecidable _) 0 (w t))≤exp (-(α*m)/8):=by
    apply le_trans _ low;apply sum_le_sum;intro t _
    by_cases wp:0<w t
    · by_cases ct:α*(m:ℝ)/8 < (countM t:ℝ)
      · simp [ok,wp,ct,not_le.mpr ct]
      · simp [ok,wp,ct,le_of_not_gt ct,w]
    · have z:w t=0:=le_antisymm (le_of_not_gt wp) ENNReal.toReal_nonneg
      change _ ≤ (if _ then w t else 0);simp [ok,wp,z]
  let T:Test E:={value:=V,meas:=cert.2.1.continuous.measurable,bounded:=⟨1,fun s=>by rw [abs_of_nonneg (cert.1 s).1];exact (cert.1 s).2⟩}
  refine ⟨T,?_,cert.2.1,fun j jr x=>cert.2.2.1 x j jr⟩
  intro x
  have mp:MeasurePreserving (fun z:Fin m→Ω=>fun i=>Y (z i)) (Measure.pi μ) (Measure.pi (fun _:Fin m=>L)):=
    measurePreserving_pi _ _ (fun i=>show MeasurePreserving Y P L from ⟨ym,rfl⟩)
  rw [iid_integral]
  change |(∫z:Fin m→E,f.value (x+∑i,z i) ∂Measure.pi (fun _=>L))-V x|≤_
  rw [←mp.map_eq,integral_map (f:=fun z:Fin m→E=>f.value (x+∑i,z i)) mp.measurable.aemeasurable (f.meas.comp (by fun_prop)).aestronglyMeasurable]
  change |(∫z:Fin m→Ω,f.value (x+∑i,Y (z i)) ∂Measure.pi μ)-V x|≤_
  rw [mark_integral μ (majorSet a S) (major_meas a sm) (fun z:Fin m→Ω=>f.value (x+∑i,Y (z i))) (f.meas.comp (im x)) (C:=1) (fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (fb _).1];exact (fb _).2)]
  exact (cert.2.2.2 x).trans (add_le_add_left cost _)
end SelfNormalized.BootstrapInterpolation
#print axioms SelfNormalized.BootstrapInterpolation.regular_pure_mask
