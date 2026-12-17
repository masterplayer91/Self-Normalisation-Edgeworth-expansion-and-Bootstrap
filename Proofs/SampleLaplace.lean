import Self_Normalized_Bootstrap

open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.CoarseSample
open Specification Experiments

def cut (z:ℝ):ℝ := if |z|≤1 then z else 0
def bad (z:ℝ):ℝ := if |z|≤1 then 0 else 1
theorem cut_meas : Measurable cut := measurable_id.ite (measurableSet_le measurable_id.abs measurable_const) measurable_const
theorem bad_meas : Measurable bad := measurable_const.ite (measurableSet_le measurable_id.abs measurable_const) measurable_const

private theorem cut_bound (z:ℝ) : exp (cut z) ≤ 1+z+2*z^2 := by
  by_cases g:|z|≤1
  · rw [cut,if_pos g];linarith [(abs_le.mp (abs_exp_sub_one_sub_id_le g)).2,sq_nonneg z]
  · rw [cut,if_neg g,exp_zero]
    have h:z≤-1 ∨ 1≤z:=by by_contra! h;exact g (abs_le.mpr ⟨by linarith [h.1],h.2.le⟩)
    rcases h with h|h <;> nlinarith [mul_nonneg (show 0≤|z| by positivity) (show 0≤|z|-1 by linarith [lt_of_not_ge g]),sq_abs z,neg_abs_le z,le_abs_self z]

private theorem bad_bound (z:ℝ) : exp (bad z) ≤ 1+2*z^2 :=by
  by_cases g:|z|≤1
  · simp [bad,g,sq_nonneg z]
  · rw [bad,if_neg g]
    have e:= (abs_le.mp (abs_exp_sub_one_sub_id_le (x:=1) (by norm_num))).2
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) (lt_of_not_ge g).le,sq_abs z]

private theorem neg_square_bound (z:ℝ): exp (-z^2)≤1-z^2+|z|^3 :=by
  by_cases h:|z|≤1
  · have h2:|-(z^2)|≤1:=by rw [abs_neg,abs_of_nonneg (sq_nonneg _)];nlinarith [mul_self_le_mul_self (abs_nonneg z) h,sq_abs z]
    have b:=(abs_le.mp (abs_exp_sub_one_sub_id_le h2)).2
    have u:=mul_le_mul_of_nonneg_left h (show 0≤|z|^3 by positivity)
    nlinarith [sq_abs z,show z^4=|z|^4 by calc z^4=(z^2)^2:=by ring
                              _=(|z|^2)^2:=by rw [sq_abs]
                              _=|z|^4:=by ring]
  · have b:=exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg z))
    nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge h) (sq_nonneg |z|),sq_abs z]

def antiScale (M:ℝ):ℝ:= (2*(1+M))⁻¹

private theorem marginalMoment {p:ℕ} (P:RowLaw p) (j:Fin p) {q M:ℝ} (mom:momentBound P q M) (k:ℕ) (l:(k:ℝ)≤q) :
    Integrable (fun x:Vec p=>|x j|^k) (P:Measure _) ∧ (∫x:Vec p,|x j|^k ∂(P:Measure _))≤1+M :=by
  have le (x:Vec p): |x j|^k≤1+|x j|^q:=by
    rcases le_or_gt |x j| 1 with sm|lg
    · linarith [pow_le_one₀ (abs_nonneg _) sm (n:=k),Real.rpow_nonneg (abs_nonneg (x j)) q]
    · rw [←Real.rpow_natCast];linarith [Real.rpow_le_rpow_of_exponent_le lg.le l]
  have ib:Integrable (fun x:Vec p=>1+|x j|^q) (P:Measure _):=(integrable_const _).add (mom j).1
  have ia:Integrable (fun x:Vec p=>|x j|^k) (P:Measure _) :=by
    apply ib.mono' (by exact ((measurable_pi_apply j).abs.pow_const k).aestronglyMeasurable)
    apply ae_of_all;intro x;change ‖|x j|^k‖ ≤ 1+|x j|^q;rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) k)];exact le x
  refine ⟨ia,(integral_mono ia ib le).trans ?_⟩
  rw [integral_add (integrable_const _) (mom j).1];simpa using add_le_add_left (mom j).2 1

/-- Three one-row exponential bounds obtained using only polynomial population moments. -/
theorem sample_laplace {p:ℕ} (P:RowLaw p) (j:Fin p) {q M:ℝ} (mq:3≤q) (mM:0≤M) (mom:momentBound P q M) (std:standardRows P) (β:ℝ) :
    let μ:Measure (Vec p):=P;let a:=antiScale M
    (∫x:Vec p, exp (cut (β*x j)) ∂μ)≤exp (2*β^2) ∧
    (∫x:Vec p, exp (bad (β*x j)) ∂μ)≤exp (2*β^2) ∧
    (∫x:Vec p,exp (-(a*x j)^2) ∂μ)≤exp (-a^2/2) :=by
  intro μ a
  have mag1:Integrable (fun x:Vec p=>|x j|) μ:=by simpa using (marginalMoment P j mom 1 (by norm_num;linarith)).1
  have i1:Integrable (fun x:Vec p=>x j) μ:=mag1.mono' (measurable_pi_apply j).aestronglyMeasurable (ae_of_all _ fun x=>le_rfl)
  have i2:Integrable (fun x:Vec p=>(x j)^2) μ:=by simpa [sq_abs] using (marginalMoment P j mom 2 (by norm_num;linarith)).1
  obtain ⟨i3,b3⟩:=marginalMoment P j mom 3 (by norm_num;linarith)
  have e2:(∫ x:Vec p,(x j)^2 ∂μ)=1:=by simpa [correl,pow_two,μ] using (std j).2
  have e1:(∫ x:Vec p,x j ∂μ)=0:=(std j).1
  have hβ:Measurable (fun x:Vec p=>β*x j):=measurable_const.mul (measurable_pi_apply j)
  have bexp {f g:Vec p→ℝ} (fm:Measurable f) (ig:Integrable g μ) (bd:∀x,exp (f x)≤g x) :
      (∫x,exp (f x) ∂μ)≤∫x,g x ∂μ :=by
    apply integral_mono _ ig bd
    apply ig.mono' fm.exp.aestronglyMeasurable
    apply ae_of_all; intro x;simpa [Real.norm_eq_abs,abs_of_pos (exp_pos _)] using bd x
  have a0:0≤a:=by dsimp [a,antiScale];positivity
  have aM:a*(1+M)=1/2:=by dsimp [a,antiScale];field_simp;ring
  constructor
  · have ig:=((integrable_const (μ:=μ) (1:ℝ)).add (i1.const_mul β)).add (i2.const_mul (2*β^2))
    have h:=bexp ((cut_meas).comp hβ) ig (fun x => (cut_bound (β*x j)).trans_eq (by dsimp;ring))
    change (∫x:Vec p,exp (cut (β*x j)) ∂μ)≤_ at h
    simp only [Pi.add_apply,Pi.one_apply] at h
    rw [integral_add (show Integrable (fun x:Vec p=>1+β*x j) μ from (integrable_const _).add (i1.const_mul β)) (i2.const_mul (2*β^2)),integral_add (integrable_const (1:ℝ)) (i1.const_mul β),integral_const_mul,integral_const_mul,e1,e2] at h
    simp at h;linarith [Real.add_one_le_exp (2*β^2)]
  constructor
  · have h:=bexp (bad_meas.comp hβ) ((integrable_const (μ:=μ) (1:ℝ)).add (i2.const_mul (2*β^2))) (fun x=>(bad_bound (β*x j)).trans_eq (by dsimp;ring))
    change (∫x:Vec p,exp (bad (β*x j)) ∂μ)≤_ at h
    simp only [Pi.add_apply] at h
    rw [integral_add (integrable_const _) (i2.const_mul _),integral_const_mul,e2] at h
    simp at h;linarith [Real.add_one_le_exp (2*β^2)]
  · have h:=bexp (f:=fun x:Vec p=> -(a*x j)^2) (by fun_prop) (((integrable_const (μ:=μ) (1:ℝ)).sub (i2.const_mul (a^2))).add (i3.const_mul (a^3))) (fun x=>(neg_square_bound (a*x j)).trans_eq (by dsimp;rw [abs_mul,abs_of_nonneg a0];ring))
    simp only [Pi.add_apply,Pi.sub_apply] at h
    rw [integral_add (show Integrable (fun x:Vec p=>1-a^2*(x j)^2) μ from (integrable_const _).sub (i2.const_mul (a^2))) (i3.const_mul (a^3)),integral_sub (integrable_const (1:ℝ)) (i2.const_mul (a^2)),integral_const_mul,integral_const_mul,e2] at h
    simp at h
    have b: a^3*(∫x:Vec p,|x j|^3 ∂μ)≤ a^2/2 :=by
      have m:=mul_le_mul_of_nonneg_left b3 (show 0≤a^3 by positivity)
      have e:a^3*(1+M)=a^2/2:=by linear_combination a^2*aM
      exact m.trans_eq e
    linarith [Real.add_one_le_exp (-a^2/2)]

end SelfNormalized.CoarseSample
