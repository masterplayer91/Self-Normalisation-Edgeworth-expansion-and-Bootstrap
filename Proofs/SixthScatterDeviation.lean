import FourthFitRegular
import CoordinateSixthDeviation
import StandardizedAnyWindow
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalMoments OrdinaryCLT EmpiricalEndpoint EmpiricalOrdinary EmpiricalTube TrueBoundedComponent BootstrapInterpolation

/-- Mean and full raw scatter are jointly near their population values, at
any fixed positive radius. The error is linear in the marginal sixth budget
even for discrete fitted populations. -/
theorem sixth_scatter_event {p:ℕ}[NeZero p]{D δ:ℝ}(dp:0<D)(ep:0<δ):
    ∃C:ℝ,0<C ∧ ∀(n:ℕ)[NeZero n](P:RowLaw p){M:ℝ},0≤M→standardRows P→momentBound P 6 M→
      (∀ᵐy ∂(P:Measure (Vec p)),‖y‖≤D*sqrt n)→
      ∃E:Set (Rows n p),(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real E≤C*(1+M)/(n:ℝ)^2 ∧
        ∀x:Rows n p,x∉E→∀j,|ravg (scatterTest j) x-∫z,scatterTest j z ∂(P:Measure (Vec p))|≤δ:=by
  let K:=1000*(1+(p:ℝ)^2)*(1+D^2)
  have kp:0<K:=by dsimp [K];positivity
  let N:ℝ:=Fintype.card (ScatterIndex p)
  have ncard:0≤N:=by dsimp [N];positivity
  refine ⟨(1+N)*K/δ^4,by positivity,?_⟩
  intro n _ P M mp std mom support
  let μ:=(P:Measure (Vec p))
  letI:IsProbabilityMeasure μ:=P.2
  let Q:=Measure.pi (fun _:Fin n=>μ)
  let v:=fun y:Vec p=>‖y‖
  let A:=D*sqrt n
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have n1:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have pp:1≤(p:ℝ):=by exact_mod_cast NeZero.pos p
  have p2:(p:ℝ)≤(p:ℝ)^2:=by nlinarith only [pp,sq_nonneg ((p:ℝ)-1)]
  have ik(k:ℕ):Integrable (fun y=>v y^k) μ:=by
    apply (integrable_const (A^k)).mono' (measurable_id.norm.pow_const k).aestronglyMeasurable
    filter_upwards [support] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hy k
  have m2: (∫y,v y^2 ∂μ)≤(p:ℝ):=by
    simpa only [v,μ,Real.rpow_two,mul_one] using (norm_moment P (by norm_num:0≤(2:ℝ)) (variance_one_budget P std)).2
  have m6: (∫y,v y^6 ∂μ)≤p*M:=by
    simpa only [v,μ,show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast] using (norm_moment P (by norm_num:0≤(6:ℝ)) mom).2
  let F:=∫y,v y^4 ∂μ
  have F0:0≤F:=integral_nonneg fun y=>pow_nonneg (norm_nonneg y) 4
  have F2:F^2≤(p:ℝ)^2*M:=by
    have h:=mixed_square μ v (fun y=>v y^3) (ik 2)
      (by convert ik 4 using 1;funext y;ring) (by convert ik 6 using 1;funext y;ring)
    simp_rw [show ∀y,v y*v y^3=v y^4 by intro y;ring,show ∀y,(v y^3)^2=v y^6 by intro y;ring] at h
    apply h.trans
    exact (mul_le_mul m2 m6 (integral_nonneg fun y=>pow_nonneg (norm_nonneg y) 6) (by positivity)).trans_eq (by ring)
  have m8:(∫y,v y^8 ∂μ)≤D^2*n*(p*M):=by
    have bd:∀ᵐy ∂μ,v y^8≤D^2*n*v y^6:=by
      filter_upwards [support] with y hy
      have z:=pow_le_pow_left₀ (norm_nonneg y) hy 2
      rw [mul_pow,sq_sqrt np.le] at z
      exact (show v y^8=v y^2*v y^6 by ring).le.trans (mul_le_mul_of_nonneg_right z (by dsimp [v];positivity))
    have h:=integral_mono_ae (ik 8) ((ik 6).const_mul (D^2*n)) bd
    rw [integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left m6 (by positivity))
  let e:=fun j:ScatterIndex p=>{x:Rows n p|δ≤|ravg (scatterTest j) x-∫z,scatterTest j z ∂μ|}
  have one(j:ScatterIndex p):Q.real (e j)≤K*(1+M)/(δ^4*n^2):=by
    let f:=scatterTest j
    let c:=∫y,f y ∂μ
    let g:=fun y=>f y-c
    have mf:Measurable f:=by cases j with
      | inl i=>exact measurable_pi_apply i
      | inr a=>exact (measurable_pi_apply a.1).mul (measurable_pi_apply a.2)
    have fbd(y):|f y|≤1+v y^2:=by cases j with
      | inl i=>exact (abs_coord y i).trans (by dsimp [v];nlinarith only [sq_nonneg (‖y‖-1),sq_nonneg ‖y‖])
      | inr a=>
        change |y a.1*y a.2|≤_
        rw [abs_mul]
        have z:=mul_le_mul (abs_coord y a.1) (abs_coord y a.2) (abs_nonneg _) (norm_nonneg _)
        dsimp only [v];nlinarith only [z]
    have fi:Integrable f μ:=((integrable_const 1).add (ik 2)).mono' mf.aestronglyMeasurable (ae_of_all _ (fun y=>fbd y))
    have cb:|c|≤1:=by cases j with
      | inl i=>change |∫y,y i ∂μ|≤1;rw [(std i).1];norm_num
      | inr a=>
        change |correl P a.1 a.2|≤1
        have cint(i:Fin p):Integrable (fun y:Vec p=>(y i)^2) μ:=by
          simpa only [Real.rpow_two,sq_abs] using ((variance_one_budget P std) i).1
        have b:=mixed_square μ (fun y:Vec p=>y a.1) (fun y:Vec p=>y a.2) (cint _) fi (cint _)
        have ze(i:Fin p):(∫y:Vec p,(y i)^2 ∂μ)=1:=by simpa only [pow_two] using (std i).2
        change |∫y:Vec p,y a.1*y a.2 ∂μ|≤1
        rw [ze,ze,mul_one] at b
        exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa only [sq_abs,one_pow] using b)
    have gbd(y):|g y|≤2+v y^2:=(abs_sub ..).trans (by linarith only [fbd y,cb])
    have bg:∀ᵐ y ∂μ,|g y|≤2+A^2:=support.mono (fun y hy=>(gbd y).trans (by have u:=pow_le_pow_left₀ (norm_nonneg y) hy 2;dsimp only [v,A];linarith))
    have mg:Measurable g:=mf.sub_const _
    have gi(k:ℕ):Integrable (fun y=>g y^k) μ:=by
      apply (integrable_const ((2+A^2)^k)).mono' (mg.pow_const k).aestronglyMeasurable
      filter_upwards [bg] with y hy;rw [Real.norm_eq_abs,abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) hy k
    have gz:(∫y,g y ∂μ)=0:=by dsimp only [g];rw [integral_sub fi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,sub_self]
    have vs:(∫y,g y^2 ∂μ)≤2*(4+F):=by
      have b(y):g y^2≤2*(4+v y^4):=by
        have t:=(pow_le_pow_left₀ (abs_nonneg _) (gbd y) 2).trans (add_pow_le (by norm_num:0≤(2:ℝ)) (sq_nonneg _) 2)
        rw [sq_abs] at t;norm_num at t;nlinarith only [t]
      have t:=integral_mono (gi 2) (((integrable_const 4).add (ik 4)).const_mul 2) b
      simpa only [Pi.add_apply,integral_const_mul,integral_add (integrable_const _) (ik 4),integral_const,measureReal_univ_eq_one,one_smul,F] using t
    have vs2:(∫y,g y^2 ∂μ)^2≤8*(16+(p:ℝ)^2*M):=by
      have t:=pow_le_pow_left₀ (integral_nonneg fun _=>sq_nonneg _) vs 2
      nlinarith only [t,F2,sq_nonneg (F-4)]
    have fs:(∫y,g y^4 ∂μ)≤8*(16+D^2*n*(p*M)):=by
      have b(y):g y^4≤8*(16+v y^8):=by
        have t:=(pow_le_pow_left₀ (abs_nonneg _) (gbd y) 4).trans (add_pow_le (by norm_num:0≤(2:ℝ)) (sq_nonneg _) 4)
        rw [Even.pow_abs (by decide:Even 4)] at t;norm_num at t;nlinarith only [t]
      have t:=integral_mono (gi 4) (((integrable_const 16).add (ik 8)).const_mul 8) b
      simp only [Pi.add_apply,integral_const_mul,integral_add (integrable_const _) (ik 8),integral_const,measureReal_univ_eq_one,one_smul] at t
      linarith only [t,m8]
    have res:=iid_fourth_deviation μ n g mg bg gz vs2 (show (∫y,g y^4 ∂μ)≤n*(8*(16+D^2*(p*M))) by nlinarith only [fs,n1]) ep
    have eq(x:Rows n p):ravg g x=ravg f x-c:=by
      simp only [ravg,g,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];field_simp <;> ring
    simp only [eq] at res
    apply res.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp [K]
    have q:=mul_le_mul_of_nonneg_right p2 mp
    have s:=mul_le_mul_of_nonneg_left q (sq_nonneg D)
    have pos:(0:ℝ)≤(p:ℝ)^2*D^2:=by positivity
    nlinarith only [pp,p2,mp,sq_nonneg D,pos,q,s,mul_nonneg pos mp,mul_nonneg (sq_nonneg (p:ℝ)) mp,mul_nonneg (sq_nonneg D) mp,sq_nonneg ((p:ℝ)-1)]
  refine ⟨⋃j,e j,(measureReal_iUnion_fintype_le _).trans ?_,fun x hx j=>le_of_lt (lt_of_not_ge (fun ge=>hx (mem_iUnion.mpr ⟨j,ge⟩)))⟩
  apply (sum_le_sum (s:=univ) (fun j _=>one j)).trans
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have t:=mul_nonneg kp.le (show 0≤1+M by linarith)
  change N*(_/_)≤_
  calc N*(K*(1+M)/(δ^4*n^2))≤(1+N)*(K*(1+M)/(δ^4*n^2)):=mul_le_mul_of_nonneg_right (by linarith) (div_nonneg t (by positivity))
       _ = _:=by ring

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.sixth_scatter_event
