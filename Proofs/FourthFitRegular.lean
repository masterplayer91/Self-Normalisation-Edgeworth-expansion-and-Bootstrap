import FourthScatterEvent
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalMoments OrdinaryCLT EmpiricalEndpoint EmpiricalOrdinary EmpiricalTube TrueBoundedComponent
variable {p n:ℕ}[NeZero p][NeZero n]

theorem three_of_four (P:RowLaw p){M:ℝ}(mom:momentBound P 4 M):momentBound P 3 (1+M):=by
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  intro j
  have dom(x:Vec p):|x j|^(3:ℝ)≤1+|x j|^(4:ℝ):=by
    rcases le_total 1 |x j| with g|g
    · exact (Real.rpow_le_rpow_of_exponent_le g (by norm_num: (3:ℝ)≤4)).trans (by linarith)
    · exact (Real.rpow_le_one (abs_nonneg _) g (by norm_num)).trans (by linarith only [Real.rpow_nonneg (abs_nonneg (x j)) (4:ℝ)])
  have ib:=((integrable_const (μ:=(P:Measure (Vec p))) (1:ℝ)).add (mom j).1)
  have it:Integrable (fun x:Vec p=>|x j|^(3:ℝ)) (P:Measure (Vec p)):=ib.mono'
    ((measurable_pi_apply j).abs.pow_const _).aestronglyMeasurable
    (ae_of_all _ (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)];exact dom x))
  refine ⟨it,(integral_mono it ib dom).trans ?_⟩
  simp only [Pi.add_apply];rw [integral_add (integrable_const _) (mom j).1,integral_const,measureReal_univ_eq_one,one_smul];linarith only [(mom j).2]

theorem support_cost (P:RowLaw p){M:ℝ}(mom:momentBound P 4 M):
    (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real {x:Rows n p|∃i,sqrt (n:ℝ)<‖x i‖}≤p*M/n:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  let A:=sqrt (n:ℝ)
  have ap:0<A:=sqrt_pos.mpr np
  let S:={z:Vec p|A<‖z‖}
  have ms:MeasurableSet S:=measurableSet_lt measurable_const measurable_id.norm
  have f: flag (p:=p) A=S.indicator (fun _=>1):=by ext z;simp [flag,S,Set.indicator]
  have tail:=PolynomialJitter.flag_expect P mom (by norm_num) ap
  rw [f,show (fun _:Vec p=>(1:ℝ))=1 by rfl,integral_indicator_one ms] at tail
  have q:A^(4:ℝ)=(n:ℝ)^2:=by rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,show 4=2*2 by norm_num,pow_mul,sq_sqrt np.le]
  rw [q] at tail
  let Q:=Measure.pi fun _:Fin n=>(P:Measure (Vec p))
  have one(i:Fin n):Q.real {x:Rows n p|A<‖x i‖}≤p*(M/(n:ℝ)^2):=by
    exact (congrArg ENNReal.toReal ((projection_preserves (P:Measure (Vec p)) i).measure_preimage ms.nullMeasurableSet)).le.trans tail
  change Q.real {x:Rows n p|∃i,A<‖x i‖}≤_
  rw [show {x:Rows n p|∃i,A<‖x i‖}=⋃i,{x:Rows n p|A<‖x i‖} by ext;simp]
  apply (measureReal_iUnion_fintype_le _).trans ((sum_le_sum (s:=univ) (fun i _=>one i)).trans ?_)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];exact le_of_eq (by field_simp [np.ne'] <;> ring)

theorem fit_four_regular {M κ Λ:ℝ}(mp:0≤M)(kp:0<κ):
    ∃D:ℝ,0<D ∧ ∀(n:ℕ)[NeZero n](P:RowLaw p),standardRows P→momentBound P 4 M→spectralBounds P κ Λ→
    ∃Z:Set (Rows n p),(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real Z≤D/n ∧ ∀x:Rows n p,x∉Z →
    ‖fittedMean x‖≤1 ∧ (∀j,1/4 ≤ inSample x j j) ∧ (∀j,1/2≤varianceScale x j ∧ varianceScale x j≤2) ∧
    spectralBounds (standardizedFitted x (varianceScale x)) (κ/2) (Λ+κ/2) ∧ (∀i,(sqrt (n:ℝ))⁻¹*‖x i‖≤1):=by
  let pp:ℝ:=p
  have pp0:0<pp:=by dsimp [pp];exact_mod_cast NeZero.pos p
  let δ:=min (1/8:ℝ) (κ/(144*pp))
  have dp:0<δ:=lt_min (by norm_num) (by positivity)
  have d1:δ≤1/8:=min_le_left ..
  have d2:δ≤κ/(144*pp):=min_le_right ..
  let C:ℝ:=(Fintype.card (ScatterIndex p):ℝ)*(1+p*M)/δ^2
  have cp:0≤C:=by dsimp only [C];positivity
  refine ⟨1+C+p*M,by positivity,?_⟩
  intro n _ P std mom spec
  let h:=(sqrt (n:ℝ))⁻¹
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have h2:h^2=(n:ℝ)⁻¹:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le]
  have nh:(n:ℝ)*h^2=1:=by rw [h2,mul_inv_cancel₀ np.ne']
  obtain ⟨E,eb,safe⟩:=cube_scatter_event P mom dp n
  let B:={x:Rows n p|∃i,sqrt (n:ℝ)<‖x i‖}
  have exb: (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real E≤C/n:=eb.trans_eq (by dsimp only [C];ring)
  refine ⟨E∪B,(measureReal_union_le ..).trans ((add_le_add exb (support_cost (n:=n) P mom)).trans ?_),?_⟩
  · rw [←add_div];apply div_le_div_of_nonneg_right _ np.le;linarith
  intro x gx
  have go:=safe x (fun v=>gx (Or.inl v))
  have av(j):|rawMean h x j|≤δ:=by
    have g:=go (Sum.inl j);change |ravg (fun z:Vec p=>z j) x-∫z,z j ∂(P:Measure (Vec p))|≤δ at g
    rw [(std j).1,sub_zero] at g;simpa only [rawMean,h2,ravg] using g
  have cov(i j):|rawSecond h x i j-correl P i j|≤δ:=by
    simpa only [rawSecond,h2,ravg,scatterTest,correl] using go (Sum.inr (i,j))
  have close(i j):|inSample x i j-correl P i j|≤2*δ:=by
    rw [inSample_raw h nh,show rawSecond h x i j-rawMean h x i*rawMean h x j-correl P i j=
        (rawSecond h x i j-correl P i j)-rawMean h x i*rawMean h x j by ring]
    apply (abs_sub ..).trans;rw [abs_mul]
    have bc:=mul_le_mul (av i) (av j) (abs_nonneg _) dp.le
    nlinarith only [bc,cov i j,mul_le_mul_of_nonneg_left d1 dp.le,dp.le]
  have ds(j):1/4 ≤ inSample x j j ∧ inSample x j j≤4:=by
    have z:=close j j;rw [(std j).2] at z;have a:=abs_le.mp z;constructor <;>linarith
  refine ⟨?_,fun j=>(ds j).1,?_,?_,?_⟩
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).2;intro j
    have id:‖fittedMean x j‖=|rawMean h x j|:=by dsimp only [fittedMean,rawMean];simp only [h2,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,Real.norm_eq_abs]
    rw [id];exact (av j).trans (by linarith only [d1])
  · intro j
    have vl:sqrt (1/4:ℝ)=1/2:=by rw [show (1/4:ℝ)=(1/2)^2 by norm_num,sqrt_sq (by norm_num)]
    have vh:sqrt (4:ℝ)=2:=by rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,sqrt_sq (by norm_num)]
    have lo:=sqrt_le_sqrt (ds j).1;have hi:=sqrt_le_sqrt (ds j).2
    rw [vl] at lo;rw [vh] at hi
    have sp:0<sqrt (inSample x j j):=by linarith
    dsimp only [varianceScale];rw [inv_eq_one_div,le_div_iff₀ sp,div_le_iff₀ sp];constructor <;>linarith
  · apply fitted_spectrum P std (three_of_four P mom) spec (by positivity) _ x (fun j=>(ds j).1) close
    have z:δ*(144*pp)≤κ:=(le_div_iff₀ (by positivity)).mp d2
    dsimp only [pp] at z;linarith only [z]
  · intro i;have bd:‖x i‖≤sqrt (n:ℝ):=le_of_not_gt (fun v=>gx (Or.inr ⟨i,v⟩))
    rw [inv_mul_eq_div,div_le_one (sqrt_pos.mpr np)];exact bd
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.fit_four_regular
