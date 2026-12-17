import CurveOrientation
import RatioSelection
open MeasureTheory Real Set Filter
open scoped ENNReal BigOperators symmDiff
noncomputable section
namespace SelfNormalized.PhysicalTail
open Specification Experiments CutProjection ScalarMarked FaceDeletion EndpointVariance PopulationAssembly
set_option maxHeartbeats 700000

private theorem sum_faces {Ω ι:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ] [Fintype ι]
    (A B:ι→Set Ω) :
    |μ.real (⋂ i,A i)-μ.real (⋂ i,B i)|≤∑ i,μ.real (A i∆B i) := by
  classical
  have sub (R T:ι→Set Ω) : (⋂ i,R i)⊆(⋂ i,T i)∪(⋃ i,R i∆T i) := by
    intro x hx;by_cases ht:x∈⋂ i,T i
    · exact Or.inl ht
    · right;rw [mem_iInter] at ht;push_neg at ht;obtain ⟨i,hi⟩:=ht
      exact mem_iUnion.mpr ⟨i,Or.inl ⟨mem_iInter.mp hx i,hi⟩⟩
  have up (R T:ι→Set Ω) : μ.real (⋂ i,R i)≤μ.real (⋂ i,T i)+∑i,μ.real (R i∆T i) :=
    (measureReal_mono (sub R T)).trans ((measureReal_union_le ..).trans (add_le_add_left (measureReal_iUnion_fintype_le _) _))
  have a:=up A B;have b:=up B A;simp_rw [symmDiff_comm (B _) (A _)] at b;exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

/-- The loss caused by applying the actual fixed nonnegative smooth cap on a retained
rectangle is exponentially small in D, after summing over all signed faces. -/
theorem retained_smooth_cap {q M H bC ρ₀ ρ J:ℝ} (hq:3≤q) (hm:0≤M) (H0:0≤H) (b0:0<bC)
    (r0:0≤ρ₀) (rsep:ρ₀<ρ) (r1:ρ<1) (J0:0≤J) (s:ℕ) (hs:2≤s) :
    ∃C:ℝ,0≤C ∧ ∀ᶠ D:ℝ in atTop,∀ {p n:ℕ} (P:RowLaw p) (sym:Bool),
    2≤n → 0<p → momentBound P q M → standardRows P → projectedGap P 1 bC ρ₀ →
    (sym=true → q≤4 ∧ ∀i j l,(∫ x:Vec p,x i*x j*x l ∂(P:Measure _))=0) →
    tailScale n p q≤exp (1-D) → (sym=false → (wScale n p)^s≤exp (1-D)) →
    ∀ {ι:Type} [Fintype ι] (I:Fin p→Set ℝ) (j:ι→Fin p) (sg weak keep:ι→Bool) (t:ι→ℝ),
    (∀i,0≤t i ∧ t i≤H*sqrt (ell p+D)) →
    (∀v:Vec p,v∈box I ↔ ∀i,accept (weak i) (keep i) (t i) (signed (sg i) (v (j i)))) →
    (∑ i,Deletion.gaussianTail (t i))≤J*D →
    let τ:=(D*paperX n p)⁻¹
    let b:=(ell p*D^(5/4:ℝ))⁻¹
    |(rowArray n P).real {x|modifiedStatistic τ CapFourier.root0 x∈box I}-
      (rowArray n P).real {x|modifiedStatistic τ (physCap fixedCap b) x∈box I}| ≤ C*exp (-2*D) := by
  obtain ⟨K,kp,main⟩:=population_mark hq hm H0 b0 r0 rsep r1 s hs
  refine ⟨2*K*J,by positivity,?_⟩
  filter_upwards [main,eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually_ge_atTop 12] with D mark D1 big
  intro p n P sym n2 hp mo st gap third tail cubic ι _ I j sg weak keep t th rep faces τ b
  have Lp:0<ell p:=by unfold ell;linarith [log_nonneg (show 1≤(p:ℝ) by exact_mod_cast hp)]
  have Dp:0<D:=by linarith
  have bp:0<b:=inv_pos.mpr (mul_pos Lp (rpow_pos_of_pos Dp _))
  let c:=CapFourier.root0
  let d:=physCap fixedCap b
  have cm:Measurable c:=by unfold c CapFourier.root0;fun_prop
  have dm:Measurable d:=by unfold d physCap;exact ((fixedCap_smooth.continuous.measurable.comp (measurable_id.div_const b)).mul cm)
  let A:=fun (f:ℝ→ℝ) (i:ι)=>{x:Rows n p|accept (weak i) (keep i) (t i) (signed (sg i) (modifiedStatistic τ f x (j i)))}
  have eqv (f:ℝ→ℝ) : {x:Rows n p|modifiedStatistic τ f x∈box I}=⋂ i,A f i :=by ext x;rw [mem_setOf_eq,rep,mem_iInter];rfl
  letI:IsProbabilityMeasure (rowArray n P):=Measure.pi.instIsProbabilityMeasure _
  rw [eqv,eqv]
  apply (sum_faces _ _ _).trans
  obtain ⟨k,l,eqn,hk,hl⟩ : ∃k l:ℕ,n=k+l ∧ k+l≤3*k ∧ k+l≤3*l :=
    ⟨n/2,n-n/2,by omega,by omega,by omega⟩
  let Λ:=ell p*D^(5/2:ℝ)
  have part (i:ι) : (rowArray n P).real (A c i∆A d i)≤(2*K*exp (-Λ*b/4))*Deletion.gaussianTail (t i) := by
    dsimp only [A]
    rw [signed_curve P (j i) (sg i) (weak i) (keep i) τ (t i) cm dm]
    let Q:=if sg i then reflected P else P
    let u:=fun y:Vec p=>truncate τ (y (j i))
    have um:Measurable u:=by unfold u truncate;exact (measurable_pi_apply (j i)).ite (measurableSet_le (measurable_pi_apply _).abs measurable_const) measurable_const
    have model : momentBound Q q M ∧ standardRows Q ∧ projectedGap Q 1 bC ρ₀ ∧
        (sym=true → q≤4 ∧ ∀e j l,(∫ x:Vec p,x e*x j*x l ∂(Q:Measure _))=0) := by
      dsimp only [Q];cases sg i
      · exact ⟨mo,st,gap,third⟩
      · exact reflected_assumptions P mo st gap sym third
    obtain ⟨qM,qS,qC,qT⟩:=model
    subst n
    let h:=(sqrt ((k+l:ℕ):ℝ))⁻¹
    let f:=fun y=>h*u y-h^2*t i/2*((u y)^2-1)
    let g:=fun y=>h^2*((u y)^2-1)
    have block (k' l':ℕ) (eqs:k'+l'=k+l) (hbl:k'+l'≤3*l') :
      ((array (Q:Measure (Vec p)) k').prod (array (Q:Measure _) l')).real (marked f g (t i) (b/2))
       ≤ K*exp (-Λ*b/4)*Deletion.gaussianTail (t i) :=by
      have r:=mark (k:=k') (l:=l') Q (j i) (t i) (b/2) sym (by omega) hbl hp (th i).1 (th i).2 (by positivity)
        qM qS qC qT (by rwa [eqs]) (by rwa [eqs])
      dsimp only at r;rw [eqs] at r
      convert r using 2 <;> dsimp [Λ] <;> ring
    have a:=block k l rfl hl
    have bnd:=block l k (Nat.add_comm ..) (by omega)
    have cr:=curve_split (Q:Measure (Vec p)) u um (fun v=>fixedCap (v/b)) (weak i) k l (th i).1 bp.le (by omega)
      (fun v=>(fixedCap_range _).1) (fun v=>(le_abs_self _).trans (fixedCap_range _).2)
      (fun v hv=>fixedCap_local _ (by rw [abs_div,abs_of_pos bp,div_le_one bp];exact hv))
    exact cr.trans ((add_le_add a bnd).trans_eq (by ring))
  have W0:0≤2*K*exp (-Λ*b/4):=by positivity
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>part i)).trans
  rw [←Finset.mul_sum];apply (mul_le_mul_of_nonneg_left faces W0).trans
  have id:Λ*b=D^(5/4:ℝ):=by
    dsimp [Λ,b];rw [show (5/2:ℝ)=5/4+5/4 by norm_num,rpow_add Dp];field_simp;ring
  have e:D^(5/4:ℝ)=D*D^(1/4:ℝ):=by rw [show (5/4:ℝ)=1+1/4 by norm_num,rpow_add Dp,rpow_one]
  change 12≤D^(1/4:ℝ) at big
  have p12:=mul_le_mul_of_nonneg_left big Dp.le
  have ed:exp (-Λ*b/4)≤exp (-3*D) := by apply exp_le_exp.mpr;rw [neg_mul,id,e];linarith
  have Dexp:D≤exp D:=by linarith [add_one_le_exp D]
  calc _ ≤ (2*K*exp (-3*D))*(J*exp D) := by gcongr
       _ = _ :=by rw [show (2*K*exp (-3*D))*(J*exp D)=(2*K*J)*(exp (-3*D)*exp D) by ring,←exp_add];congr 2;ring
end SelfNormalized.PhysicalTail
end
