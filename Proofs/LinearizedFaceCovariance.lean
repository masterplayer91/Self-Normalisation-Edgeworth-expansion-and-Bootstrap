import LinearizedRowDrift
open MeasureTheory Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary

theorem correlation_entry_le_one {p:ℕ}[NeZero p](P:RowLaw p){M:ℝ}(std:standardRows P)
    (mom:momentBound P 3 M)(i j:Fin p):|correl P i j|≤1:=by
  let μ:=(P:Measure (Vec p));letI:IsProbabilityMeasure μ:=P.2
  obtain ⟨_,fin⟩:=masked_inputs P mom (show (0:ℝ)<1 by norm_num)
  let a:=fun x:Vec p=>x i*x i
  let b:=fun x:Vec p=>x j*x j
  have maj(x:Vec p):‖x i*x j‖≤(1/2:ℝ)*(a x+b x):=by
    rw [Real.norm_eq_abs,abs_mul];dsimp only [a,b]
    nlinarith only [sq_nonneg (|x i|-|x j|),sq_abs (x i),sq_abs (x j)]
  have d:=norm_integral_le_of_norm_le (μ:=μ) (((fin i i).1.add (fin j j).1).const_mul (1/2:ℝ)) (ae_of_all _ maj)
  change ‖∫x,x i*x j ∂μ‖≤∫x,1/2*(x i*x i+x j*x j) ∂μ at d
  rw [Real.norm_eq_abs,integral_const_mul,integral_add (fin i i).1 (fin j j).1] at d
  change |correl P i j|≤(1/2)*(correl P i i+correl P j j) at d
  simpa only [(std i).2,(std j).2,one_add_one_eq_two,one_div,inv_mul_cancel₀ (show (2:ℝ)≠0 by norm_num)] using d

theorem faceCorrection_meas {p:ℕ}(P:RowLaw p)(L:Fin p→Fin p→Fin p→ℝ):
    Measurable (faceCorrection P L):=by
  apply measurable_pi_lambda;intro j;dsimp only [faceCorrection];fun_prop

theorem faceCorrection_bound {p:ℕ}[NeZero p](P:RowLaw p)(L:Fin p→Fin p→Fin p→ℝ){M K:ℝ}
    (std:standardRows P)(mom:momentBound P 3 M)(K0:0≤K)(bound:∀j i k,|L j i k|≤K)(w:Vec p):
    ‖faceCorrection P L w‖≤((p:ℝ)^2*K)*(1+‖w‖^2):=by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2;intro j
  rw [Real.norm_eq_abs];dsimp only [faceCorrection]
  have raw(i k):|w i*w k-correl P i k|≤1+‖w‖^2:=by
    apply (abs_sub ..).trans;rw [abs_mul]
    nlinarith only [correlation_entry_le_one P std mom i k,mul_le_mul (abs_coord w i) (abs_coord w k) (abs_nonneg _) (norm_nonneg w)]
  have one(i k):|L j i k*(w i*w k-correl P i k)|≤K*(1+‖w‖^2):=by
    rw [abs_mul];exact mul_le_mul (bound j i k) (raw i k) (abs_nonneg _) K0
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun k _=>one i k)))).trans_eq
  simp;ring

/-- The actual centered finite-row linearization has explicit moment and
covariance bounds, including all off-diagonal entries. They hold for atomic
parent laws and arbitrary joint skewness. -/
theorem faceRow_centered {p:ℕ}[NeZero p](P:RowLaw p){M h K:ℝ}
    (std:standardRows P)(mom:momentBound P 3 M)(hp:0<h)(h1:h≤1)
    (L:Fin p→Fin p→Fin p→ℝ)(K0:0≤K)(bound:∀j i k,|L j i k|≤K):
    let μ:=(P:Measure (Vec p));let z:=faceRow P L h
    let b:=fun j=>∫x,z x j ∂μ
    let A:=(p:ℝ)^2*K;let J:=1+(p:ℝ)*M;let d:=h^2*((p:ℝ)*M)*(1+A)
    (∀i j,|((∫x,(z x i-b i)*(z x j-b j) ∂μ)-correl P i j)| ≤
      h*(1+4*A+4*A^2)*J+d^2) ∧
    (∀j,Integrable (fun x=>z x j-b j) μ ∧ (∫x,z x j-b j ∂μ)=0 ∧
         Integrable (fun x=>(z x j-b j)^2) μ ∧ Integrable (fun x=>|z x j-b j|^3) μ ∧
         (∫x,|z x j-b j|^3 ∂μ)≤4*(4*(1+A)^3*J+d^3)):=by
  intro μ z b A J d
  letI:IsProbabilityMeasure μ:=P.2
  have mZ:Measurable z:=faceRow_meas P L h
  have zj(j):Measurable (fun x=>z x j):=(measurable_pi_apply _).comp mZ
  obtain ⟨⟨im,third⟩,cov⟩:=linearized_moments P mom hp h1 (show 0≤A by dsimp [A];positivity)
    (faceCorrection P L) (faceCorrection_meas P L) (faceCorrection_bound P L std mom K0 bound)
  change Integrable (fun x=>‖z x‖^3) μ at im
  have qint(g:Vec p→ℝ)(mg:Measurable g)(major:∀x,|g x|≤1+‖z x‖^2):Integrable g μ:=
    quadratic_integrable μ z mZ im g mg zero_le_one (by simpa using major)
  have l1(j):Integrable (fun x=>z x j) μ:=qint _ (zj j) (fun x=>(abs_coord _ _).trans (by nlinarith only [sq_nonneg (‖z x‖-1)]))
  have l2(i j):Integrable (fun x=>z x i*z x j) μ:=qint _ ((zj _).mul (zj _)) (fun x=>by
    rw [abs_mul];nlinarith only [mul_le_mul (abs_coord (z x) i) (abs_coord (z x) j) (abs_nonneg _) (norm_nonneg _)])
  obtain ⟨_,fin⟩:=masked_inputs P mom hp
  have drift(j):|b j|≤d:=faceRow_drift P std mom hp L bound j
  constructor
  · intro i j
    have c1:=cov i j
    change |∫x,z x i*z x j-x i*x j ∂μ|≤h*(1+4*A+4*A^2)*J at c1
    rw [integral_sub (l2 i j) (fin i j).1] at c1
    have eqn:(∫x,(z x i-b i)*(z x j-b j) ∂μ)=(∫x,z x i*z x j ∂μ)-b i*b j:=by
      simp_rw [show ∀x,(z x i-b i)*(z x j-b j)=z x i*z x j-(b i*(z x j)+b j*(z x i))+b i*b j by intro;ring]
      have ui:Integrable (fun x=> b i*z x j) μ:=(l1 j).const_mul _
      have uj:Integrable (fun x=> b j*z x i) μ:=(l1 i).const_mul _
      have uij:Integrable (fun x=> b i*z x j+b j*z x i) μ:=ui.add uj
      have qij:Integrable (fun x=>z x i*z x j-(b i*z x j+b j*z x i)) μ:=(l2 i j).sub uij
      rw [integral_add qij (integrable_const (b i*b j)),integral_sub (l2 i j) uij,
        integral_add ui uj,integral_const_mul,integral_const_mul,integral_const]
      simp only [measureReal_univ_eq_one,one_smul];change _- (b i*b j+b j*b i)+b i*b j=_;ring
    rw [eqn,show (∫x,z x i*z x j ∂μ)-b i*b j-correl P i j=((∫x,z x i*z x j ∂μ)-correl P i j)-b i*b j by ring]
    apply (abs_sub ..).trans;rw [abs_mul]
    exact add_le_add c1 (by simpa only [pow_two] using mul_le_mul (drift i) (drift j) (abs_nonneg _) ((abs_nonneg _).trans (drift i)))
  · intro j
    let f:=fun x=>z x j-b j
    have mf:Measurable f:=(zj _).sub measurable_const
    have i1:Integrable f μ:=(l1 _).sub (integrable_const _)
    have ze:(∫x,f x ∂μ)=0:=by dsimp only [f];rw [integral_sub (l1 _) (integrable_const _),integral_const];simp [b]
    have i2:Integrable (fun x=>f x^2) μ:=by
      have raw:Integrable (fun x=>(z x j)^2) μ:=by simpa only [pow_two] using l2 j j
      exact (((memLp_two_iff_integrable_sq (zj _).aestronglyMeasurable).2 raw).sub (memLp_const (b j))).integrable_sq
    have m3(x):|f x|^3≤4*(‖z x‖^3+d^3):=by
      have be:= (abs_sub (z x j) (b j)).trans (add_le_add (abs_coord _ _) (drift j))
      have aa:=add_pow_le (norm_nonneg (z x)) ((abs_nonneg _).trans (drift j)) 3
      norm_num at aa
      exact (pow_le_pow_left₀ (abs_nonneg _) be 3).trans aa
    have ig:Integrable (fun x=>4*(‖z x‖^3+d^3)) μ:=(im.add (integrable_const _)).const_mul _
    have i3:Integrable (fun x=>|f x|^3) μ:=ig.mono' (mf.abs.pow_const (3:ℕ)).aestronglyMeasurable
      (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)];exact m3 x)
    refine ⟨i1,ze,i2,i3,(integral_mono i3 ig m3).trans ?_⟩
    rw [integral_const_mul,integral_add im (integrable_const _),integral_const];simp only [measureReal_univ_eq_one,one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add_right third _) (by norm_num)
end SelfNormalized.OrdinaryCLT
