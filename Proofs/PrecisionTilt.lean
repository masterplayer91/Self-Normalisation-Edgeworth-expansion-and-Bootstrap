import LocalExponential
open MeasureTheory Real Set Filter Finset
open scoped Topology ENNReal BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification GrowingGaussian EmpiricalGaussian OperatorCylinder
open GaussianOrthant (bil)

abbrev Entries (p:ℕ):=Fin p→Fin p→ℝ
abbrev Tilt (p:ℕ):=Entries p×Vec p
def mproj {p:ℕ}(i j:Fin p):Tilt p→L[ℝ]ℝ:=
  ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin p=>ℝ) j).comp
   (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin p=>Vec p) i)).comp (ContinuousLinearMap.fst ℝ _ _)
def vproj {p:ℕ}(i:Fin p):Tilt p→L[ℝ]ℝ:=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin p=>ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)
def canonical {p:ℕ}(x:Vec p):Tilt p→L[ℝ]ℝ:=
  (∑i,∑j,(x i*x j) • mproj i j)+∑i,x i • vproj i

theorem canonical_cont (p:ℕ):Continuous (canonical (p:=p)):=by
  unfold canonical;exact (continuous_finset_sum _ fun i _=>continuous_finset_sum _ fun j _=>((continuous_apply i).mul (continuous_apply j)).smul continuous_const).add
    (continuous_finset_sum _ fun i _=>(continuous_apply i).smul continuous_const)

theorem canonical_apply {p:ℕ}(x:Vec p)(q:Tilt p):canonical x q=bil q.1 x x+dotProduct q.2 x:=by
  simp only [canonical,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change (∑i,∑j,x i*x j*q.1 i j)+∑i,x i*q.2 i=_
  simp [bil,dotProduct,mul_comm,mul_left_comm,mul_assoc]

def tiltConst (p:ℕ):ℝ:=(p:ℝ)^2+p+1
theorem tiltConst_pos (p:ℕ):0<tiltConst p:=by unfold tiltConst;positivity

theorem canonical_bound {p:ℕ}(x:Vec p):‖canonical x‖≤tiltConst p*(1+qsize x):=by
  have an:0≤qsize x:=Finset.sum_nonneg (fun i _=>sq_nonneg (x i))
  have k0(i:Fin p):(x i)^2≤qsize x:=Finset.single_le_sum (fun j (_:j∈Finset.univ)=>sq_nonneg (x j)) (Finset.mem_univ i)
  have ku(i:Fin p):|x i|≤1+qsize x:=by nlinarith only [k0 i,sq_abs (x i),sq_nonneg (|x i|-1),an]
  refine (canonical x).opNorm_le_bound (mul_nonneg (tiltConst_pos p).le (by linarith)) ?_
  intro z;rw [canonical_apply,Real.norm_eq_abs]
  have mat(i j:Fin p):|z.1 i j|≤‖z‖:=by simpa only [Real.norm_eq_abs] using ((norm_le_pi_norm (z.1 i) j).trans (norm_le_pi_norm z.1 i)).trans (norm_fst_le z)
  have vec(i:Fin p):|z.2 i|≤‖z‖:=by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm z.2 i).trans (norm_snd_le z)
  have bl:=entry_form z.1 mat x
  have vlim:|dotProduct z.2 x|≤p*(‖z‖*(1+qsize x)):=by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc _≤∑_:Fin p,‖z‖*(1+qsize x):=Finset.sum_le_sum (fun i _=>by rw [abs_mul];exact mul_le_mul (vec i) (ku i) (abs_nonneg _) (norm_nonneg _))
         _=_:=by simp
  apply (abs_add_le ..).trans ((add_le_add bl vlim).trans ?_)
  dsimp [tiltConst];nlinarith [sq_nonneg (p:ℝ),norm_nonneg z,an,mul_nonneg (sq_nonneg (p:ℝ)) (norm_nonneg z),mul_nonneg an (norm_nonneg z)]

def tiltKernel {p:ℕ}(J:M p)(S:Set (Vec p))(Q:Tilt p):ℝ:=
  ∫x in S,shape J x*exp (canonical x Q)

theorem tilt_analytic {p:ℕ}(J:M p)(S:Set (Vec p)){l:ℝ}(lp:0<l)
    (lo:∀x,l*qsize x≤bil J x x):AnalyticAt ℝ (tiltKernel J S) 0:=by
  let c:=l/(4*tiltConst p)
  have cp:0<c:=div_pos lp (mul_pos (by norm_num) (tiltConst_pos p))
  have cb:c*tiltConst p=l/4:=by dsimp [c];field_simp [(tiltConst_pos p).ne'];ring
  let A:=fun x:Vec p=>c • canonical x
  let w:=fun x:Vec p=>Real.toNNReal (shape J x)
  let μ:Measure (Vec p):=(volume.restrict S).withDensity (fun x=>w x)
  have wc:Measurable w:=by dsimp [w,shape,bil];fun_prop
  have wv(x:Vec p):(w x:ℝ)=shape J x:=Real.coe_toNNReal _ (exp_pos _).le
  have am:Continuous A:=continuous_const.smul (canonical_cont p)
  have moment:Integrable (fun x=>exp ‖A x‖) μ:=by
    apply (integrable_withDensity_iff_integrable_smul wc).2
    have k:Integrable (fun x:Vec p=>exp (l/4)*rad p (l/2) x) (volume.restrict S):=((rad_int p (half_pos lp)).const_mul _).integrableOn
    apply k.mono' (wc.aemeasurable.aestronglyMeasurable.smul am.norm.rexp.aestronglyMeasurable)
    apply ae_of_all;intro x
    change ‖(w x:ℝ)*exp ‖A x‖‖≤_
    rw [wv,shape,Real.norm_eq_abs,abs_of_pos (mul_pos (exp_pos _) (exp_pos _)),rad,←exp_add,←exp_add]
    apply exp_le_exp.mpr
    have b:=mul_le_mul_of_nonneg_left (canonical_bound x) cp.le
    rw [←mul_assoc,cb] at b;have nn:‖A x‖≤c*‖canonical x‖:=by exact (norm_smul_le c (canonical x)).trans_eq (by rw [Real.norm_of_nonneg cp.le])
    linarith [lo x]
  have has:=analytic_laplace_unit μ A am.stronglyMeasurable moment
  have eq(z:Tilt p): (∫x,exp (A x (c⁻¹ • z)) ∂μ)=tiltKernel J S z:=by
    rw [integral_withDensity_eq_integral_smul wc];apply integral_congr_ae;apply ae_of_all;intro x
    change (w x:ℝ)*exp ((c • canonical x) (c⁻¹ • z))=_
    simp [wv,ContinuousLinearMap.smul_apply,smul_eq_mul,cp.ne',tiltKernel,mul_assoc]
  have H:AnalyticAt ℝ (fun z:Tilt p=>c⁻¹ • z) 0:=(c⁻¹ • (ContinuousLinearMap.id ℝ (Tilt p))).analyticAt 0
  have h0:AnalyticAt ℝ (fun z:Tilt p=>∫x,exp (A x z) ∂μ) (c⁻¹ • (0:Tilt p)):=by simpa using has
  have q:=h0.comp (x:=0) H
  simpa only [Function.comp_def,eq] using q

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.tilt_analytic
