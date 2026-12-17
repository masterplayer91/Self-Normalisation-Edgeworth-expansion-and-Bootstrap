import NativePopulationRestore
import TangentRelative
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators ENNReal symmDiff
noncomputable section
namespace SelfNormalized.AdaptiveRestore
open Experiments Specification ScalarMarked EndpointVariance FaceDeletion AdaptiveMarks PhysicalTail ScalarTangent
theorem normal_tail (x:ℝ):CriticalProducts.survival GaussianSymbols.normal x=Deletion.gaussianTail x:=by
  unfold CriticalProducts.survival Deletion.gaussianTail
  rw [←compl_Iic,measureReal_compl measurableSet_Iic,measureReal_univ_eq_one];rfl

theorem third_budget {n:ℕ}{r h τ:ℝ} (tp:0<τ)(norm:(n:ℝ)*r^2=1)(size:r*h*τ=1):
    r*h^3=(n:ℝ)/τ^3 :=by
  apply (eq_div_iff (pow_ne_zero 3 tp.ne')).mpr
  have hs:=congrArg (fun x:ℝ=>x^3) size
  dsimp at hs
  linear_combination (n:ℝ)*hs-r*h^3*τ^3*norm

private theorem corr {x h r γ:ℝ} (x2:2≤x)(xh:x≤h)(rp:0≤r):
    |γ*r*(1+2*x^2)*ScalarEdgeworth.density x/6|≤(|γ| *r*h^3)*Deletion.gaussianTail x:=by
  let Q:=Deletion.gaussianTail x
  have q0:0≤Q:=ENNReal.toReal_nonneg
  have d0:0≤ScalarEdgeworth.density x:=gaussianPDFReal_nonneg ..
  have xx:0<x:=by linarith
  have md:=GaussianTailMoment.mills_lower x
  change x*ScalarEdgeworth.density x≤(1+x^2)*CriticalProducts.survival GaussianSymbols.normal x at md
  rw [normal_tail] at md
  have db:ScalarEdgeworth.density x≤(2*x)*Q:=by
    apply (mul_le_mul_iff_of_pos_left xx).mp;apply md.trans
    have u:1≤x^2:=one_le_pow₀ (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right u q0]
  have c:(1+2*x^2)/6≤x^2/2:=by nlinarith only [one_le_pow₀ (by linarith :1≤x) (n:=2)]
  have h3:x^3≤h^3:=pow_le_pow_left₀ xx.le xh _
  rw [abs_div,abs_mul,abs_mul,abs_mul,abs_of_nonneg rp,abs_of_nonneg d0,abs_of_nonneg (by positivity : 0≤1+2*x^2),abs_of_pos (by norm_num : (0:ℝ)<6)]
  calc _ =(|γ| *r)*(((1+2*x^2)/6)*ScalarEdgeworth.density x):=by ring
       _≤(|γ| *r)*((x^2/2)*((2*x)*Q)):=mul_le_mul_of_nonneg_left (mul_le_mul c db d0 (by positivity)) (by positivity)
       _=(|γ| *r)*x^3*Q:=by ring
       _≤_:=by gcongr

theorem actual_affine_upper {q M b ρ₀ ρ:ℝ} (q3:3≤q)(q4:q≤4)(m0:0≤M)(bc:0<b)
    (rn:0≤ρ₀)(rg:ρ₀<ρ)(r1:ρ<1):affineUpper q M b ρ₀:=by
  obtain ⟨η,B,ep,bp,vals⟩:=tangent_relative q3 q4 m0 bc rn rg r1
  let K:=max 1 η⁻¹
  have k1:1≤K:=le_max_left ..
  have kp:0<K:=by linarith
  refine ⟨K,2+2*B,kp,by positivity,?_⟩
  filter_upwards [vals,eventually_gt_atTop (0:ℝ)] with τ band τp
  intro p n P j r x h n2 sc rp x2 hh size mom std gap γ f qs ws
  let u:=|γ| *r*h^3
  let F:=(n:ℝ)*τ^(-q)
  have xn:0≤x:=by linarith
  have hk:K⁻¹≤η:=by apply (inv_le_comm₀ kp ep).mpr;exact le_max_right ..
  have k1':K⁻¹≤1:=inv_le_one_of_one_le₀ k1
  have ua:u=(n:ℝ)* |γ|/τ^3:=by dsimp only [u];rw [mul_assoc,third_budget τp sc size];ring
  have Fp:0≤F:=by dsimp [F];positivity
  have up:0≤u:=by dsimp [u];have :0≤h:=xn.trans ((le_max_right ..).trans hh);positivity
  have Fk:F≤K⁻¹:=by rw [←one_div];apply (le_div_iff₀ kp).mpr;dsimp only [F];nlinarith only [qs]
  have uk:u≤K⁻¹:=by rw [←one_div];apply (le_div_iff₀ kp).mpr;rw [ua];nlinarith only [ws,show (n:ℝ)*K* |γ|/τ^3=(n:ℝ)* |γ|/τ^3*K by ring]
  have ub:=band P j r x h true (by omega) sc rp xn hh size mom std gap (Fk.trans hk) (uk.trans hk)
  have eq(v:Vec p):tangentRow j r τ x v=f v:=by dsimp [f,tangentRow];ring
  simp_rw [eq] at ub
  let Q:=Deletion.gaussianTail x
  have Qn:0≤Q:=ENNReal.toReal_nonneg
  have neg:=le_abs_self (-(γ*r*(1+2*x^2)*ScalarEdgeworth.density x/6))
  rw [abs_neg] at neg
  have corr':=neg.trans (corr x2 ((le_max_right ..).trans hh) rp.le)
  have u2:u^2≤1:=pow_le_one₀ up (uk.trans k1')
  change |(array (P:Measure _) n).real {z|x≤rowsum f z}-Q+γ*r*(1+2*x^2)*ScalarEdgeworth.density x/6|≤B*Q*(F+u^2) at ub
  have low:= (abs_le.mp ub).2
  have add:=mul_le_mul_of_nonneg_left (add_le_add (Fk.trans k1') u2) (mul_nonneg bp.le Qn)
  have pay:=mul_le_mul_of_nonneg_right (uk.trans k1') Qn
  dsimp only [u,Q] at *;nlinarith only [low,corr',add,pay]
end SelfNormalized.AdaptiveRestore
