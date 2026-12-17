import SelfNormalized.Section822OneFirst
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open Section811.Bridge

variable {C:ℝ}
theorem spike_mgf4 [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)} (j:Fin p)
    (an:0≤M) (cn:0≤C) (ru:rate n p≤1)
    (fi:Integrable (fun y=>y j^4) (P:Measure (Vec p)))
    (six:(∫y,y j^4 ∂(P:Measure (Vec p)))≤M) :
    let g:=fun x:Vec p=>C * min 1 ((√(logSize n p)/√(n:ℝ)*|x j|)^3)
    (∫x,exp (g x) ∂(P:Measure (Vec p)))^n≤exp (C*exp C*(1+M)):=by
  intro g
  let μ:Measure (Vec p):=P
  let a:=√(logSize n p)/√(n:ℝ)
  let N:=C*exp C*a^3
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have ap:0<a:=by unfold a;positivity
  have nn:0≤N:=by unfold N;positivity
  have gt(x:Vec p):g x≤C:=mul_le_of_le_one_right cn (min_le_left ..)
  have gm:Measurable g:=by dsimp only [g];fun_prop
  have ii:Integrable (fun x=>exp (g x)) μ:=by
    apply (integrable_const (exp C)).mono' gm.exp.aestronglyMeasurable
    filter_upwards with x;rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (gt x)
  have dom(x:Vec p):exp (g x)≤N*(1+(x j)^4)+1:=by
    have q:=mul_le_mul_of_nonneg_right (add_one_le_exp (-g x)) (exp_nonneg (g x))
    rw [←exp_add,neg_add_cancel,Real.exp_zero] at q
    have u:|x j|^3 ≤ 1+(x j)^4:=by
      by_cases h:|x j|≤1
      · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
      · have w:=pow_le_pow_right₀ (le_of_not_ge h) (by decide : 3≤4)
        rw [←abs_pow (x j) 4, abs_of_nonneg (by positivity : 0 ≤ x j^4)] at w
        exact w.trans (le_add_of_nonneg_left zero_le_one)
    have l:g x≤C*(a*|x j|)^3:=mul_le_mul_of_nonneg_left (min_le_right ..) cn
    have h:=mul_le_mul l (exp_le_exp.mpr (gt x)) (exp_nonneg _) (by positivity)
    rw [mul_pow] at h
    have f:=mul_le_mul_of_nonneg_left u nn
    unfold N at f ⊢
    linarith only [h,f,q]
  have zi:Integrable (fun x:Vec p=>N*(1+(x j)^4)+1) μ:=
    (((integrable_const _).add fi).const_mul N).add (integrable_const _)
  have z:=integral_mono ii zi dom
  have i₁:Integrable (fun x:Vec p=>1+(x j)^4) μ:=(integrable_const _).add fi
  have i₂:Integrable (fun x:Vec p=>N*(1+(x j)^4)) μ:=i₁.const_mul _
  rw [integral_add i₂ (integrable_const (1:ℝ)),integral_const_mul,
    integral_add (integrable_const (1:ℝ)) (show Integrable (fun y=>y j^4) μ from fi)] at z
  simp only [integral_const,measureReal_univ_eq_one,smul_eq_mul,one_mul] at z
  have k:=z.trans (add_one_le_exp _)
  refine (pow_le_pow_left₀ (integral_nonneg fun _=>exp_nonneg _) k n).trans ?_
  rw [←exp_nat_mul]
  have r:(n:ℝ)*a^3=rate n p:=by
    rw [rate_sqrt_form]
    unfold a
    rw [div_pow,pow_succ _ 2,pow_succ _ 2,sq_sqrt dp.le,sq_sqrt np.le]
    field_simp;ring
  apply exp_le_exp.mpr
  unfold N
  exact le_trans (le_of_eq (by ring :
    (n:ℝ)*(C*exp C*a^3*(1+∫x,x j^4 ∂(P:Measure (Vec p)))) =
    (C*exp C*(1+∫x,x j^4 ∂(P:Measure (Vec p))))*(n*a^3))) (by
      rw [r]
      have jn:0≤∫x,x j^4 ∂(P:Measure (Vec p)):=integral_nonneg (fun _=>by positivity)
      exact (mul_le_of_le_one_right (by positivity) ru).trans
        (mul_le_mul_of_nonneg_left (add_le_add_left six (1:ℝ)) (by positivity)))

end OrdinaryWildThreeHalves.EvenFit.One
