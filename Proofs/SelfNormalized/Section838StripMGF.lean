import SelfNormalized.Section838StripCoord
import O41Mills
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 1350000
-- Fourth-moment remainder and truncated linear transform from
-- OrdinaryWildThreeHalves.lean lines 12463--12471 and 14298--14364.
theorem cut_remainder_fourth {lo:ℝ} (lp:0<lo) (y:ℝ):
    |y-cut lo y|≤y^4/lo^3:=by
  by_cases b:|y|≤lo
  · simp only [cut,if_pos b,sub_self,abs_zero];positivity
  · simp only [cut,if_neg b,sub_zero]
    apply (le_div_iff₀ (pow_pos lp 3)).mpr
    have h:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp.le (le_of_lt (lt_of_not_ge b)) 3) (abs_nonneg y)
    calc |y| *lo^3≤|y| *|y|^3:=h
         _ = y^4:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,←sq_abs y,←pow_mul];ring
theorem cut_linear_mgf_general {p n:ℕ} (P:ProbabilityMeasure (Vec p)) {M κ K H a L:ℝ}
    (data:dataClass P M κ K) (j:Fin p) (hp:0<H) (an:0≤a) (lev:a*H≤L):
    (∫x:Rows n p,exp (∑i,a*cut H (x i j)) ∂Base.sample P n)≤
      exp ((n:ℝ)*(a*(M/H^3)+a^2/2+(4+exp 1)*exp L*a^3*(1+M))):=by
  let μ:Measure (Vec p):=P
  let X:=fun x:Vec p=>x j
  let Y:=fun x:Vec p=>cut H (x j)
  let Z:=fun x:Vec p=>a*Y x
  have xm:Measurable X:=measurable_pi_apply _
  have ym:Measurable Y:=(cut_measurable _).comp xm
  have zm:Measurable Z:=measurable_const.mul ym
  have yi:Integrable Y μ:=int_bdd _ ym (fun y=>abs_cut_cap hp.le _)
  have xi2:Integrable (fun x=>X x^2) μ:=by
    apply ((integrable_const (1:ℝ)).add (data.1 j).2.2.1).mono' (xm.pow_const 2).aestronglyMeasurable
    filter_upwards with x;change |x j^2|≤1+x j^4;rw [abs_of_nonneg (sq_nonneg _)];nlinarith only [sq_nonneg (x j^2-1)]
  have xi:=((memLp_two_iff_integrable_sq xm.aestronglyMeasurable).mpr xi2).integrable one_le_two
  have mu:(∫x,Y x ∂μ)≤M/H^3:=by
    have all:=norm_integral_le_of_norm_le (f:=fun x=>Y x-X x) ((data.1 j).2.2.1.div_const (H^3)) (ae_of_all μ fun x=>by
      rw [Real.norm_eq_abs,abs_sub_comm];exact cut_remainder_fourth hp _)
    rw [integral_sub yi xi,show (∫x,X x ∂μ)=0 from (data.1 j).1,sub_zero,Real.norm_eq_abs,integral_div] at all
    exact ((le_abs_self _).trans all).trans (div_le_div_of_nonneg_right (data.1 j).2.2.2 (by positivity))
  have y2(x):Y x^2≤X x^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_cut_le H (x j)) 2
  have yi2:Integrable (fun x=>Y x^2) μ:=xi2.mono' (ym.pow_const 2).aestronglyMeasurable
    (ae_of_all μ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact y2 x)
  have e2:(∫x,Y x^2 ∂μ)≤1:=(integral_mono yi2 xi2 y2).trans_eq (data.1 j).2.1
  have y3(x):|Y x|^3≤1+X x^4:=by
    apply (pow_le_pow_left₀ (abs_nonneg _) (abs_cut_le H (x j)) 3).trans
    by_cases l:|x j|≤1
    · have b:=pow_le_pow_left₀ (abs_nonneg _) l 3;dsimp only [X];rw [one_pow] at b;nlinarith only [b,sq_nonneg ((x j)^2)]
    · have b:=pow_le_pow_right₀ (le_of_lt (lt_of_not_ge l)) (by decide:3≤4)
      rw [show |x j|^4=x j^4 by rw [←abs_pow,abs_of_nonneg (by positivity)]] at b
      dsimp only [X];linarith
  have bi:Integrable (fun x=>1+X x^4) μ:=(integrable_const _).add (data.1 j).2.2.1
  have yc:Integrable (fun x=>|Y x|^3) μ:=bi.mono' (ym.abs.pow_const 3).aestronglyMeasurable
    (ae_of_all μ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤|Y x|^3)];exact y3 x)
  have e3:(∫x,|Y x|^3 ∂μ)≤1+M:=by
    have h:=integral_mono yc bi y3
    rw [integral_add (integrable_const _) (data.1 j).2.2.1,integral_const,measureReal_univ_eq_one,one_smul] at h
    exact h.trans (add_le_add_left (data.1 j).2.2.2 1)
  have cap(x):|Z x|≤L:=by dsimp only [Z];rw [abs_mul,abs_of_nonneg an];exact (mul_le_mul_of_nonneg_left (abs_cut_cap hp.le _) an).trans lev
  let B:ℝ:=(4+exp 1)*exp L*a^3
  have bn:0≤B:=by dsimp only [B];positivity
  have row(x): exp (Z x)≤1+a*Y x+(a^2/2)*Y x^2+B*|Y x|^3:=by
    let z:=Z x
    have tay:=complex_quadratic_remainder (z:ℂ)
    have common:(Complex.exp (z:ℂ)-(1+(z:ℂ)+(z:ℂ)^2/2))=((exp z-(1+z+z^2/2):ℝ):ℂ):=by push_cast;rfl
    rw [common,Complex.norm_real,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at tay
    have a:exp z-(1+z+z^2/2)≤(4+exp 1)*exp L*|z|^3:=((le_abs_self _).trans tay).trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (cap x)) (by positivity)) (by positivity)
    dsimp only [z,Z] at a;rw [abs_mul,abs_of_nonneg an,mul_pow] at a
    dsimp only [Z,B];nlinarith only [a]
  have ei:Integrable (fun x=>exp (Z x)) μ:=int_bdd _ zm.exp (V:=exp L) (fun x=>by rw [abs_of_pos (exp_pos _)];exact exp_le_exp.mpr ((le_abs_self _).trans (cap x)))
  have Ai:Integrable (fun x=>1+a*Y x) μ:=(integrable_const _).add (yi.const_mul _)
  have Bi:Integrable (fun x=>1+a*Y x+(a^2/2)*Y x^2) μ:=Ai.add (yi2.const_mul (a^2/2))
  have one:=integral_mono ei (Bi.add (yc.const_mul B)) row
  change (∫x,exp (Z x) ∂μ)≤∫x,(1+a*Y x+(a^2/2)*Y x^2)+B*|Y x|^3 ∂μ at one
  rw [integral_add Bi (yc.const_mul B),integral_add Ai (yi2.const_mul _),integral_add (integrable_const _) (yi.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul] at one
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at one
  let u:=a*(M/H^3)+a^2/2+B*(1+M)
  have r:(∫x,exp (Z x) ∂μ)≤exp u:=by
    apply one.trans;apply (le_trans _ (Real.add_one_le_exp u));dsimp only [u]
    linarith only [mul_le_mul_of_nonneg_left mu an,mul_le_mul_of_nonneg_left e2 (show 0≤a^2/2 by positivity),mul_le_mul_of_nonneg_left e3 bn]
  let ms:=fun _:Fin n=>(⟨μ⟩:MeasureSpace (Vec p))
  have iid:=@integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _=>Vec p) (fun _ x=>exp (Z x)) ms (fun _=>inferInstanceAs (SigmaFinite μ))
  change (∫w,∏i,exp (Z (w i)) ∂Base.sample P n)=∏_:Fin n,∫x,exp (Z x) ∂μ at iid
  change (∫w,exp (∑i,Z (w i)) ∂Base.sample P n)≤exp ((n:ℝ)*u)
  simp_rw [Real.exp_sum];rw [iid,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (integral_nonneg fun _=>exp_nonneg _) r _

#print axioms cut_linear_mgf_general
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
