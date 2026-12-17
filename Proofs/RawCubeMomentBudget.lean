import RawTrialModel
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Specification Experiments ShiftedInversion
open PolynomialBandShift (Frame features)
open EmpiricalFrequency

theorem radial_sq {p:ℕ}(x:V p):‖x‖^2≤∑j,(x j)^2:=by
  let q:=∑j,(x j)^2
  have qp:0≤q:=sum_nonneg (fun j _=>sq_nonneg _)
  have bound:‖x‖≤sqrt q:=by
    apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg q)).2;intro i
    apply le_sqrt_of_sq_le;rw [Real.norm_eq_abs,sq_abs];exact single_le_sum (fun j _=>sq_nonneg (x j)) (mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans_eq (sq_sqrt qp)

theorem quartic_trial_model {p q n:ℕ}(hn:0<n){Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (X:Ω→V p)(A:Matrix (Fin p) (Fin p) ℝ)(F:Frame p q 2){B b ρ κ K:ℝ}
    (xm:Measurable X)(supp:∀x,(sqrt (n:ℝ))⁻¹*‖X x‖≤B)
    (mean:∀j,∫x,X x j ∂μ=0)(cov:∀i j,∫x,X x i*X x j ∂μ=(A*A.transpose) i j)
    (diag:∀i,(A*A.transpose) i i=1)
    (sp:∀w:V p,κ*rowEnergy w≤GaussianOrthant.bil (A*A.transpose) w w ∧ GaussianOrthant.bil (A*A.transpose) w w≤K*rowEnergy w)
    (gap:∀t∈PolynomialBandShift.band b (2*maxFreq n p),
      ‖∫x,liftedPhase (fun i y=>features F i (X y)) t x ∂μ‖≤ρ):
    RawTrialModel (n:=n) μ X (fun y=>1+‖X y‖) A F (1+B) (2+2*p) 1 b ρ κ K ((8*(1+∫x,‖X x‖^4 ∂μ))/(n:ℝ)):=by
  let h:=(sqrt (n:ℝ))⁻¹
  let r:=fun y=>1+‖X y‖
  let N:=(n:ℝ)
  have np:0<N:=by dsimp [N];exact_mod_cast hn
  have n1:1≤N:=by dsimp [N];exact_mod_cast hn
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have h1:h≤1:=inv_le_one_of_one_le₀ (by simpa only [sqrt_one] using sqrt_le_sqrt n1)
  have nh:N*h^2=1:=by dsimp [N,h];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne']
  have nh4:N*h^4=N⁻¹:=by have heq:h^2=N⁻¹:=(eq_inv_of_mul_eq_one_right nh);rw [show 4=2*2 by norm_num,pow_mul,heq];field_simp [np.ne'];ring
  have bounded(x):‖X x‖≤B/h:= (le_div_iff₀ hp).2 (by simpa [mul_comm,h] using supp x)
  have im(k:ℕ):Integrable (fun x=>‖X x‖^k) μ:=by
    apply (integrable_const (μ:=μ) ((B/h)^k)).mono' (xm.norm.pow_const _).aestronglyMeasurable
    exact ae_of_all _ (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)];exact pow_le_pow_left₀ (norm_nonneg _) (bounded x) _)
  have fm(j:Fin p):MemLp (fun x=>X x j) 4 μ:=by
    apply MemLp.of_bound (f:=fun x=>X x j) (μ:=μ) (((measurable_pi_apply j).comp xm).aestronglyMeasurable) (B/h)
    exact ae_of_all _ (fun x=>(norm_le_pi_norm _ _).trans (bounded x))
  have sxi(i:Fin p):Integrable (fun x=>(X x i)^2) μ:=((fm i).mono_exponent (by norm_num : (2:ENNReal)≤4)).integrable_sq
  have x2(i:Fin p):(∫x,(X x i)^2 ∂μ)=1:=by simpa [pow_two,diag] using cov i i
  have i2: (∫x,‖X x‖^2 ∂μ)≤(p:ℝ):=by
    apply (integral_mono (im 2) (integrable_finset_sum _ (fun i _=>sxi i)) (fun x=>radial_sq (X x))).trans_eq
    rw [integral_finset_sum _ (fun i _=>sxi i)];simp only [x2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have product(i j:Fin p):Integrable (fun x=>X x i*X x j) μ:=
    ((fm i).mono_exponent (by norm_num : (2:ENNReal)≤4)).integrable_mul ((fm j).mono_exponent (by norm_num : (2:ENNReal)≤4))
  have entry(i j:Fin p):‖(A*A.transpose) i j‖≤1:=by
    rw [←cov i j,Real.norm_eq_abs];apply (abs_integral_le_integral_abs ..).trans
    have u(x):|X x i*X x j|≤((X x i)^2+(X x j)^2)/2:=by
      rw [abs_mul];nlinarith only [sq_nonneg (|X x i|-|X x j|),sq_abs (X x i),sq_abs (X x j)]
    apply (integral_mono (product i j).abs (((sxi i).add (sxi j)).div_const 2) u).trans_eq
    rw [integral_div];simp only [Pi.add_apply];rw [integral_add (sxi i) (sxi j),x2,x2];norm_num
  have yM: Measurable r:=measurable_const.add xm.norm
  have ir(k:ℕ):Integrable (fun x=>r x^k) μ:=by
    apply (integrable_const (μ:=μ) ((1+B/h)^k)).mono' (yM.pow_const _).aestronglyMeasurable
    exact ae_of_all _ (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (show 0≤r x by dsimp [r];positivity) _)];exact pow_le_pow_left₀ (by dsimp [r];positivity) (by dsimp [r];linarith only [bounded x]) _)
  have r2:(∫x,r x^2 ∂μ)≤2+2*(p:ℝ):=by
    have a:=integral_mono (ir 2) ((integrable_const (μ:=μ) 2).add ((im 2).const_mul 2))
      (fun x=>show r x^2≤2+2*‖X x‖^2 by dsimp [r];nlinarith only [sq_nonneg (‖X x‖-1)])
    change (∫x,r x^2 ∂μ)≤∫x,2+2*‖X x‖^2 ∂μ at a
    rw [integral_add (integrable_const _) ((im 2).const_mul _),integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] at a
    linarith
  have r4:(∫x,r x^4 ∂μ)≤8*(1+∫x,‖X x‖^4 ∂μ):=by
    have g(u:ℝ):(1+u)^4≤8*(1+u^4):=by
      have p:(1+u)^2≤2*(1+u^2):=by nlinarith only [sq_nonneg (1-u)]
      have q:=pow_le_pow_left₀ (sq_nonneg (1+u)) p 2
      nlinarith only [q,sq_nonneg (1-u^2)]
    have a:=integral_mono (ir 4) (((integrable_const (μ:=μ) 1).add (im 4)).const_mul 8)
      (fun x=>show r x^4≤8*(1+‖X x‖^4) from g _)
    change (∫x,r x^4 ∂μ)≤∫x,8*(1+‖X x‖^4) ∂μ at a
    simpa only [integral_const_mul,integral_add (integrable_const _) (im 4),integral_const,measureReal_univ_eq_one,one_smul] using a
  have power(k:ℕ):(∫x,(h*r x)^k ∂μ)=h^k*(∫x,r x^k ∂μ):=by simp_rw [mul_pow];rw [integral_const_mul]
  refine ⟨xm,yM,(pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i=>(pi_norm_le_iff_of_nonneg zero_le_one).2 (entry i)),fm,mean,cov,diag,sp,?_,?_,?_,?_,gap⟩
  · intro x;change 1≤1+‖X x‖ ∧ h*(1+‖X x‖)≤1+B ∧ _;exact ⟨by linarith [norm_nonneg (X x)],by linarith only [h1,supp x],by linarith⟩
  · change N⁻¹≤8*(1+∫x,‖X x‖^4 ∂μ)/N;rw [inv_eq_one_div];apply div_le_div_of_nonneg_right _ np.le
    have i:0≤∫x,‖X x‖^4 ∂μ:=integral_nonneg (fun x=>by positivity);linarith
  · change N*(∫x,(h*r x)^2 ∂μ)≤_;rw [power,←mul_assoc,nh,one_mul];exact r2
  · change N*(∫x,(h*r x)^4 ∂μ)≤_;rw [power,←mul_assoc,nh4,←div_eq_inv_mul];exact div_le_div_of_nonneg_right r4 np.le
end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.quartic_trial_model
