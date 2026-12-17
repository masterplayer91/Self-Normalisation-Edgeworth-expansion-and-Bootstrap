import ActualTwoLevels
import CenteredLiftReservoir
import ReservoirMasks

open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification PolynomialBandShift PolynomialJitter EmpiricalFrequency TrueBoundedComponent
open EmpiricalOrdinary EmpiricalTube

/-- Removing at most tail probability e changes a bounded complex phase by
at most 2e after renormalising the retained component. -/
theorem conditional_phase_dist {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (S:Set Ω)(sm:MeasurableSet S)(f:Ω→ℂ)(fm:Measurable f)(fb:∀x,‖f x‖≤1):
    ‖(∫x,f x ∂conditional μ S)-(∫x,f x ∂μ)‖≤2*μ.real Sᶜ:=by
  let a:=∫x,f x ∂conditional μ S
  let b:=∫x,f x ∂conditional μ Sᶜ
  have integr : ∀(ν:Measure Ω)[IsProbabilityMeasure ν],Integrable f ν:=fun ν _=>
    (integrable_const (μ:=ν) (1:ℝ)).mono' fm.aestronglyMeasurable (ae_of_all _ fb)
  have bound : ∀(ν:Measure Ω)[IsProbabilityMeasure ν],‖∫x,f x ∂ν‖≤1:=fun ν _=>by
    simpa using norm_integral_le_of_norm_le_const (μ:=ν) (ae_of_all _ fb)
  have formula(T:Set Ω):(∫x,f x ∂μ.restrict T)=μ.real T • (∫x,f x ∂conditional μ T):=by
    rw [←weight_cond μ T,integral_smul_measure]
    rfl
  have split:(∫x,f x ∂μ)=μ.real S • a + μ.real Sᶜ • b:=by
    calc _ = ∫x,f x ∂(μ.restrict S+μ.restrict Sᶜ):=by rw [Measure.restrict_add_restrict_compl sm]
         _ = _:=by rw [integral_add_measure (integr μ).restrict (integr μ).restrict,formula,formula]
  have su:μ.real Sᶜ=1-μ.real S:=by rw [measureReal_compl sm,measureReal_univ_eq_one]
  have id:a-(μ.real S • a+μ.real Sᶜ • b)=μ.real Sᶜ • (a-b):=by
    simp only [smul_sub,sub_add_eq_sub_sub,su,sub_smul,one_smul]
  change ‖a-_‖≤_
  rw [split,id,norm_smul,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  have ab:=norm_sub_le a b
  have aa:=bound (conditional μ S);have bb:=bound (conditional μ Sᶜ)
  change ‖a‖≤1 at aa;change ‖b‖≤1 at bb
  calc _ ≤ μ.real Sᶜ * 2:=mul_le_mul_of_nonneg_left (by linarith) measureReal_nonneg
       _ = _:=mul_comm ..

/-- One bounded retained component of the actual polynomial lift. Constants
are uniform over all standardized parents, including empirical parents with
only a finite frequency window and unrestricted fitted sixth moments. -/
theorem native_window_core {p k d:ℕ}[NeZero k](F:Frame p k d){ρ:ℝ}(r0:0≤ρ)(r1:ρ<1):
    ∃D B v:ℝ,0<D ∧ 0<B ∧ 0≤v ∧ v<1 ∧ ∀(P:RowLaw p),standardRows P→∀b R:ℝ,
      localBand F P b R ρ →
      let S: Set (V p):={x|‖x‖≤D}
      let μ : Measure (V p) := P
      let ν := centeredLiftLaw F (conditional μ S)
      1/2 ≤ μ.real S ∧ (∀ᵐz ∂ν,∀i,|z i|≤B) ∧
      (∀i,∫z,z i ∂ν=0) ∧
      ∀w:EV k,sqrt k*b≤‖w‖→‖w‖≤R→‖charFun ν w‖≤v:=by
  let e:=(1-ρ)/8
  have ep:0<e:=by dsimp [e];linarith
  obtain ⟨D,dp,tail⟩:=flag_uniform (p:=p) (by norm_num:0<(2:ℝ)) (by norm_num:0≤(1:ℝ)) ep
  obtain ⟨U,up,ub⟩:=bounded_features F D
  refine ⟨D,2*U+1,ρ+2*e,dp,by positivity,by positivity,by dsimp [e];linarith,?_⟩
  intro P std b R gap S μ ν
  letI:IsProbabilityMeasure μ:=P.2
  have ms:MeasurableSet S:=measurableSet_le measurable_id.norm measurable_const
  have bad:μ.real Sᶜ≤e:=by
    have h:=tail P (variance_one_budget P std)
    have fl:flag (p:=p) D=Sᶜ.indicator (1:V p→ℝ):=by ext x;simp [flag,S,Set.indicator,not_le]
    rwa [fl,integral_indicator_one ms.compl] at h
  have mass:1/2≤μ.real S:=by rw [measureReal_compl ms,measureReal_univ_eq_one] at bad;dsimp only [e] at bad;linarith
  have nz:μ S≠0:=by intro z;rw [measureReal_def,z,ENNReal.toReal_zero] at mass;norm_num at mass
  have supp:∀ᵐx ∂conditional μ S,x∈S:=by
    rw [conditional,if_neg nz]
    exact Measure.ae_smul_measure (ae_restrict_mem ms) _
  obtain ⟨bd,cen,band⟩:=centered_lift_properties F (conditional μ S) up
    (fun i=>supp.mono (fun x hx=>ub x hx i))
    (fun t ht=>show ‖cf F (conditional μ S) t‖≤ρ+2*e from by
      let f:=phase F t
      have st:=conditional_phase_dist μ S ms f (phase_meas F t) (fun x=>(unitPhase F t x).le)
      have tri:=norm_add_le ((∫x,f x ∂conditional μ S)-(∫x,f x ∂μ)) (∫x,f x ∂μ)
      rw [sub_add_cancel] at tri
      change ‖∫x,f x ∂conditional μ S‖≤_
      exact tri.trans (by linarith only [st,gap t ht,bad]))
  refine ⟨mass,bd.mono (fun z hz i=>le_trans (hz i) (by linarith)),cen,band⟩

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.native_window_core
