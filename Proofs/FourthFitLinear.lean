import FourthFitRegular
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalMoments OrdinaryCLT EmpiricalEndpoint EmpiricalOrdinary EmpiricalTube TrueBoundedComponent
variable {p n:ℕ}[NeZero p][NeZero n]

theorem fit_four_linear {κ Λ:ℝ}(kp:0<κ):
    ∃D:ℝ,0<D ∧ ∀{M:ℝ},0≤M→∀(n:ℕ)[NeZero n](P:RowLaw p),standardRows P→momentBound P 4 M→spectralBounds P κ Λ→
    ∃Z:Set (Rows n p),(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real Z≤D*(1+p*M)/n ∧ ∀x:Rows n p,x∉Z →
    ‖fittedMean x‖≤1 ∧ (∀j,1/4 ≤ inSample x j j) ∧ (∀j,1/2≤varianceScale x j ∧ varianceScale x j≤2) ∧
    spectralBounds (standardizedFitted x (varianceScale x)) (κ/2) (Λ+κ/2) ∧ (∀i,(sqrt (n:ℝ))⁻¹*‖x i‖≤1):=by
  let pp:ℝ:=p
  have pp0:0<pp:=by dsimp [pp];exact_mod_cast NeZero.pos p
  let δ:=min (1/8:ℝ) (κ/(144*pp))
  have dp:0<δ:=lt_min (by norm_num) (by positivity)
  have d1:δ≤1/8:=min_le_left ..
  have d2:δ≤κ/(144*pp):=min_le_right ..
  let C0:ℝ:=(Fintype.card (ScatterIndex p):ℝ)/δ^2
  refine ⟨2+C0,by dsimp only [C0];positivity,?_⟩
  intro M mp
  let C:ℝ:=(Fintype.card (ScatterIndex p):ℝ)*(1+p*M)/δ^2
  have cp:0≤C:=by dsimp only [C];positivity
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
  · rw [←add_div];apply div_le_div_of_nonneg_right _ np.le
    have eq:C=C0*(1+p*M):=by dsimp only [C,C0];ring
    nlinarith only [eq,mul_nonneg (Nat.cast_nonneg p:0≤(p:ℝ)) mp]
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
#print axioms SelfNormalized.EmpiricalReservoir.fit_four_linear
