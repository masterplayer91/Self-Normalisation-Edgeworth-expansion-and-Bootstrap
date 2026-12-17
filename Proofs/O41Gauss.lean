import O41Bounds
import O41Heat
noncomputable section

-- OrdinaryWildThreeHalves.lean, lines 11393 to 11410
section
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves
open WildCountSupport.Specification (standardRows spectralBounds correl)
open WildCountSupport.PopulationAssembly (standardArray correlatedObservation gaussianWeight violations)
open WildCountSupport.ProjectionSummation (countMoment_integral countHolder_estimate)

theorem gaussian_class_from_data {p:ℕ} (P:ProbabilityMeasure (Vec p)) {M κ K:ℝ}
    (data:dataClass P M κ K): standardRows P ∧ spectralBounds P κ K:=by
  constructor
  · intro j
    exact ⟨(data.1 j).1,(by simpa only [correl,sq] using (data.1 j).2.1)⟩
  · intro z
    have h:=block_population_form P data (fun i:Fin p=>i) z
    change (∑i,∑j,z i*(correl P i j*z j))=_ at h
    simp_rw [←mul_assoc] at h
    simpa only [←h] using data.2 z

-- OrdinaryWildThreeHalves.lean, lines 11427 to 11479
def upperIntersection {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ) (J:Finset (Fin p)) (t:ℝ):ℝ:=
  (standardArray p).real (exceed (correlatedObservation A) J t)

def gaussianMaxCDF {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ) (s:ℝ):ℝ:=
  (standardArray p).real {g|∀j,correlatedObservation A g j≤s}

/-- The weighted sum of all genuine Gaussian intersection probabilities is
bounded independently of the dimension at a central reference threshold. -/
theorem central_gaussian_intersection_sum {p:ℕ} [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ) {M κ K z η s:ℝ} (data:dataClass P M κ K)
    (fac:∀i j,(∑l,A i l*A j l)=correl P i j) (Kp:0<K) (zp:0≤z) (ep:0<η)
    (central:η≤gaussianMaxCDF A s):
    (∑J:Finset (Fin p),z^J.card*upperIntersection A J s)≤
      exp (((1+z)^K-1)*(-log η)):=by
  cases p with
  | zero => exact False.elim (NeZero.ne (0:ℕ) rfl)
  | succ p =>
    let I:=fun _:Fin (p+1)=>Iic s
    let G:=gaussianWeight A I
    let X:=correlatedObservation A
    let N:=fun g=>violations I (X g)
    let μ:=standardArray (p+1)
    letI : IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
    have xm:Measurable X:=by unfold X correlatedObservation;fun_prop
    have hp:=gaussian_class_from_data P data
    have hh:=WildCountSupport.GaussianCountClosure.countHolder_intervals P A Kp hp.1 hp.2 fac I
      (fun _=>Set.ordConnected_Iic) (fun _=>measurableSet_Iic)
    have m(T):MeasurableSet (N ⁻¹' {T}):=(WildCountSupport.PopulationAssembly.measurable_pattern I (fun _=>measurableSet_Iic) T).preimage xm
    have sub(j:Fin (p+1)):0≤WildCountSupport.RectangleSieve.intersection G {j} ∧ WildCountSupport.RectangleSieve.intersection G {j}≤1:=by
      change 0≤WildCountSupport.RectangleSieve.intersection (WildCountSupport.RectangleSieve.atoms μ N) {j} ∧ _
      rw [WildCountSupport.RectangleSieve.atoms_intersection μ N m]
      constructor
      · exact measureReal_nonneg
      · change WildCountSupport.RectangleSieve.intersection (WildCountSupport.RectangleSieve.atoms μ N) {j}≤_
        rw [WildCountSupport.RectangleSieve.atoms_intersection μ N m];exact measureReal_le_one
    have zeroG:G ∅=gaussianMaxCDF A s:=by
      change μ.real (N ⁻¹' {∅})=μ.real _
      congr 1;ext g
      change (violations I (X g)=∅) ↔ ∀j,X g j≤s
      simp [violations,WildCountSupport.ProjectionSummation.exitPattern,I,Finset.filter_eq_empty_iff]
    have keep:exp (-(4*(-log η/4)))≤G ∅:=by
      rw [zeroG,show -(4*(-log η/4))=log η by ring,Real.exp_log ep];exact central
    have est:=countHolder_estimate G _ K (-log η/4) z Kp sub zp keep hh
    have count:=countMoment_integral μ N m z
    have eqN(g):N g=univ.filter (fun j=>s<X g j):=by
      ext j;simp [N,violations,WildCountSupport.ProjectionSummation.exitPattern,I]
    have w:=weighted_intersections μ X (fun j=>(measurable_pi_apply j).comp xm) s z
    change (∑J:Finset (Fin (p+1)),z^J.card*μ.real (exceed X J s))≤_
    rw [w];simp_rw [←eqN];rw [←count]
    exact est.trans_eq (by congr 1;ring)

end OrdinaryWildThreeHalves
end

-- OrdinaryWildThreeHalves.lean, lines 11835 to 11906
section
open Real MeasureTheory ProbabilityTheory Set Finset Filter
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves
def normalTail (t:ℝ):ℝ:=(gaussianReal 0 1).real (Ioi t)

theorem central_gaussian_tail_budget {p:ℕ} [NeZero p] (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ) {M κ K η s:ℝ} (data:dataClass P M κ K)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (Kp:0<K) (ep:0<η) (central:η≤gaussianMaxCDF A s):
    (p:ℝ)*normalTail s≤exp (((2:ℝ)^K-1)*(-log η)):=by
  classical
  let X:=WildCountSupport.PopulationAssembly.correlatedObservation A
  let μ:=WildCountSupport.PopulationAssembly.standardArray p
  have xm:Measurable X:=by unfold X WildCountSupport.PopulationAssembly.correlatedObservation;fun_prop
  have diag (i):(A*A.transpose) i i=1:=by simpa only [Matrix.mul_apply,Matrix.transpose_apply] using (fac i i).trans ((gaussian_class_from_data P data).1 i).2
  have marg(j:Fin p):μ.map (fun g=>X g j)=gaussianReal 0 1:=by
    have m:=WildCountSupport.ProjectedSandwich.factorLaw_marginal A diag j
    rw [WildCountSupport.ProjectedSandwich.factorLaw,Measure.map_map (measurable_pi_apply j)
      (show Measurable A.mulVec by unfold Matrix.mulVec dotProduct;fun_prop)] at m
    exact m
  have f(j:Fin p):upperIntersection A {j} s=normalTail s:=by
    have h:exceed X {j} s=(fun g=>X g j) ⁻¹' Ioi s:=by ext g;simp [exceed]
    change μ.real (exceed X {j} s)=(gaussianReal 0 1).real (Ioi s)
    rw [h,←marg j,map_measureReal_apply (show Measurable (fun g=>X g j) from (measurable_pi_apply j).comp xm) measurableSet_Ioi]
  let S:Finset (Finset (Fin p)):=univ.image (fun j:Fin p=>{j})
  have si:(∑J∈S,upperIntersection A J s)=(p:ℝ)*normalTail s:=by
    dsimp only [S];rw [Finset.sum_image (by intro a ha b hb H;simpa using H : Set.InjOn (fun j:Fin p=>({j}:Finset (Fin p))) (↑(Finset.univ : Finset (Fin p)) : Set (Fin p)))]
    simp_rw [f];simp
  have g:=central_gaussian_intersection_sum P A data fac Kp (show 0≤(1:ℝ) by norm_num) ep central
  norm_num only [one_pow,one_mul,one_add_one_eq_two] at g
  rw [←si]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _=>measureReal_nonneg)).trans g

def normalTailConstant:ℝ:=(sqrt (2*π))⁻¹*exp (-2)
theorem normalTailConstant_pos:0<normalTailConstant:=by unfold normalTailConstant;positivity

/-- A Mills lower bound with an explicit constant from an interval of
length (1+t)⁻¹. -/
theorem normal_tail_lower {t:ℝ} (tn:0≤t):normalTailConstant*exp (-t^2/2)/(1+t)≤normalTail t:=by
  let d:ℝ:=(1+t)⁻¹
  let f:=WildCountSupport.ScalarEdgeworth.density
  let w:=normalTailConstant*exp (-t^2/2)
  have tp:0<1+t:=by linarith
  have dp:0<d:=inv_pos.mpr tp
  have du:d≤1:=by dsimp only [d];exact inv_le_one_of_one_le₀ (by linarith)
  have id:d*(1+t)=1:=inv_mul_cancel₀ tp.ne'
  have wd:w≤f (t+d):=by
    dsimp only [w,f,normalTailConstant];rw [WildCountSupport.ScalarEdgeworth.density_closed,mul_assoc,←exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    nlinarith only [id,dp.le,du,mul_nonneg dp.le (sub_nonneg.mpr du)]
  have fd(y:ℝ)(hy:y∈Ioc t (t+d)):w≤f y:=by
    apply wd.trans
    dsimp only [f];rw [WildCountSupport.ScalarEdgeworth.density_closed,WildCountSupport.ScalarEdgeworth.density_closed]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    have z:=pow_le_pow_left₀ (tn.trans hy.1.le) hy.2 2
    linarith only [z]
  have comp:=setIntegral_mono_on ((integrableOn_const (μ:=(volume:Measure ℝ)) (s:=Ioc t (t+d)) (C:=w)).mpr (Or.inr (by rw [Real.volume_Ioc];exact ENNReal.ofReal_lt_top)))
      (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc fd
  have id2:(∫ y in Ioc t (t+d),w ∂volume)=w*d:=by
    rw [setIntegral_const,Real.volume_real_Ioc_of_le (by linarith),smul_eq_mul];ring
  have prob:(gaussianReal 0 1).real (Ioc t (t+d))=∫y in Ioc t (t+d),f y:=by
    unfold Measure.real;rw [gaussianReal_apply_eq_integral _ (by norm_num : (1:NNReal) ≠ 0)]
    exact ENNReal.toReal_ofReal (integral_nonneg fun y=>gaussianPDFReal_nonneg 0 1 y)
  change w*d≤(gaussianReal 0 1).real (Ioi t)
  rw [←id2]
  exact comp.trans ((le_of_eq prob.symm).trans (measureReal_mono Ioc_subset_Ioi_self))

end OrdinaryWildThreeHalves
end

-- OrdinaryWildThreeHalves.lean, lines 19599 to 19667
section
open Real MeasureTheory ProbabilityTheory Set Finset
open WildCountSupport.PopulationAssembly (standardArray correlatedObservation)
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves

theorem std_gaussian_one_sided_tail {s:ℝ} (sp:0≤s):
    (gaussianReal 0 1).real (Ici s)≤exp (-s^2/2):=by
  let μ:=gaussianReal 0 1
  have mg(t:ℝ):mgf id μ t=exp (t^2/2):=by
    simpa only [zero_mul,zero_add,NNReal.coe_one,one_mul] using mgf_gaussianReal (μ:=0) (v:=1) (X:=id) (p:=μ) (by simp [μ]) t
  have it:Integrable (fun x=>exp (s*id x)) μ:=mgf_pos_iff.mp ((mg s).symm ▸ exp_pos _)
  have h:=measure_ge_le_exp_mul_mgf (μ:=μ) (X:=id) s sp it
  rw [mg,←Real.exp_add] at h
  exact h.trans_eq (by congr 1;ring)

theorem gaussian_maximum_right_tail {p:ℕ} (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    {M κ K s:ℝ} (data:dataClass P M κ K) (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (sp:0≤s):1-gaussianMaxCDF A s≤(p:ℝ)*exp (-s^2/2):=by
  let μ:=standardArray p
  letI : IsProbabilityMeasure μ:=by dsimp only [μ,standardArray];infer_instance
  let X:=correlatedObservation A
  let E:=fun j:Fin p=>{x:Vec p | s≤X x j}
  have xm(j:Fin p):Measurable (fun z=>X z j):=by dsimp only [X,correlatedObservation];fun_prop
  have m(j:Fin p):μ.map (fun z=>X z j)=gaussianReal 0 1:=by
    have d(i:Fin p):(A*A.transpose) i i=1:=(fac i i).trans ((gaussian_class_from_data P data).1 i).2
    have q:=WildCountSupport.ProjectedSandwich.factorLaw_marginal A d j
    have me:Measurable A.mulVec:=by unfold Matrix.mulVec dotProduct;fun_prop
    rw [WildCountSupport.ProjectedSandwich.factorLaw,Measure.map_map (measurable_pi_apply _) me] at q
    exact q
  have one(j:Fin p):μ.real (E j)≤exp (-s^2/2):=by
    change μ.real ((fun z=>X z j) ⁻¹' Ici s)≤_
    rw [←map_measureReal_apply (xm j) measurableSet_Ici,m]
    exact std_gaussian_one_sided_tail sp
  let B: Set (Vec p):={x|∀j,X x j≤s}
  have bm:MeasurableSet B:=by unfold B;rw [setOf_forall];exact MeasurableSet.iInter fun j=>measurableSet_le (xm j) measurable_const
  have incl:Bᶜ⊆⋃j,E j:=by
    intro x hx;change ¬∀j,X x j≤s at hx;push_neg at hx
    obtain ⟨j,hj⟩:=hx;exact Set.mem_iUnion.mpr ⟨j,hj.le⟩
  change 1-μ.real B≤_
  rw [←measureReal_univ_eq_one (μ:=μ),←measureReal_compl bm]
  apply (measureReal_mono (μ:=μ) incl).trans ((measureReal_iUnion_fintype_le (μ:=μ) E).trans ?_)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) fun j _=>one j

def gaussianSaddleCap (η:ℝ):ℝ:=sqrt (2*(1-log η))

theorem gaussian_moving_saddle_cap {n p:ℕ} [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    {M κ K s η:ℝ} (data:dataClass P M κ K) (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (ep:0<η) (eu:η<1) (central:gaussianMaxCDF A s≤1-η):
    max s 0 ≤ gaussianSaddleCap η*sqrt (logSize n p):=by
  let D:=logSize n p
  have d1:1≤D:=logSize_ge_one n p
  have dn:0≤D:=zero_le_one.trans d1
  have ppos:0<(p:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have le:log η≤0:=Real.log_nonpos ep.le eu.le
  have pp:0≤2*(1-log η):=by linarith
  rcases le_or_gt s 0 with h|h
  · rw [max_eq_right h];exact mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  · rw [max_eq_left h.le]
    have z:=gaussian_maximum_right_tail P A data fac h.le
    have bound:η≤(p:ℝ)*exp (-s^2/2):=by linarith only [central,z]
    have lg:=Real.log_le_log ep bound
    rw [Real.log_mul ppos.ne' (exp_pos _).ne',Real.log_exp] at lg
    have pbd:log (p:ℝ)≤D:=by change _≤1+log n+log p;linarith only [Real.log_natCast_nonneg n]
    apply (sq_le_sq₀ h.le (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
    rw [mul_pow,sq_sqrt pp,sq_sqrt dn]
    nlinarith only [pbd,lg,mul_nonneg (neg_nonneg.mpr le) (sub_nonneg.mpr d1)]
end OrdinaryWildThreeHalves
end
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators ENNReal NNReal Topology
namespace OrdinaryWildThreeHalves
open WildCountSupport.PopulationAssembly (standardArray)

-- OrdinaryWildThreeHalves.lean, lines 12883 to 12886
theorem maxcdf_monotone {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ):Monotone (gaussianMaxCDF A):=by
  intro t s ts
  letI : IsProbabilityMeasure (standardArray p):=Measure.pi.instIsProbabilityMeasure _
  exact measureReal_mono (μ:=standardArray p) (fun g h j=>(h j).trans ts)

-- OrdinaryWildThreeHalves.lean, lines 31907 to 31925

/-- A central population Gaussian threshold supplies the Gaussian density
weight needed to sum scalar strip prices, for either sign of the threshold. -/
theorem central_exponential_price {p:ℕ}[NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    {M κ K η t:ℝ} (data:dataClass P M κ K)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (kp:0<K) (ep:0<η) (central:η≤gaussianMaxCDF A t):
    (p:ℝ)*exp (-(t^2)/2)≤(exp (((2:ℝ)^K-1)*(-log η))/normalTailConstant)*(1+|t|):=by
  have b:=normal_tail_lower (abs_nonneg t)
  rw [sq_abs] at b
  have monot:normalTail |t|≤normalTail t:=measureReal_mono (Set.Ioi_subset_Ioi (le_abs_self _))
  have d:0<1+|t|:=by positivity
  have cross:=mul_le_mul_of_nonneg_left (b.trans monot) (Nat.cast_nonneg p)
  have budget:=cross.trans (central_gaussian_tail_budget P A data fac kp ep central)
  have pn:0<normalTailConstant:=normalTailConstant_pos
  rw [←mul_div_assoc] at budget
  have y:=(div_le_iff₀ d).mp budget
  rw [div_mul_eq_mul_div];apply (le_div_iff₀ pn).mpr
  convert y using 1;ring
end OrdinaryWildThreeHalves
end
end
