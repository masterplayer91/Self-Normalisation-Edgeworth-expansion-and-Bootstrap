import JitterRootStability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalJitterRoot
open Experiments Specification EmpiricalFrequency
variable {p:ℕ}

def uniph (b:ℝ)(u:ℝ):ℂ:=Complex.exp (((b*u:ℝ):ℂ)*Complex.I)

theorem cos_expect {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (Y:Ω→ℝ)(ym:Measurable Y)(b ρ:ℝ)(gap:‖∫x,uniph b (Y x) ∂μ‖≤ρ):
    (∫x,Real.cos (b*Y x) ∂μ)≤ρ:=by
  have me:Measurable (fun x=>uniph b (Y x)):=by unfold uniph;fun_prop
  have it:Integrable (fun x=>uniph b (Y x)) μ:=(integrable_const (μ:=μ) (1:ℝ)).mono' me.aestronglyMeasurable
    (ae_of_all _ fun x=>(Complex.norm_exp_ofReal_mul_I _).le)
  have re:=integral_re it
  have eq(x:Ω):(uniph b (Y x)).re=Real.cos (b*Y x):=Complex.exp_ofReal_mul_I_re _
  change (∫x,(uniph b (Y x)).re ∂μ)=(∫x,uniph b (Y x) ∂μ).re at re
  simp only [eq] at re
  rw [re]
  exact (Complex.re_le_norm _).trans gap

/-- Only one characteristic-function evaluation per coordinate is used.
This covers discrete empirical parents and their next empirical resamples. -/
theorem bad_energy (μ:Measure (Vec p))[IsProbabilityMeasure μ](n:ℕ){b ρ:ℝ}(bp:0<b)(r0:0≤ρ)(ru:ρ<1)
    (gap:∀j:Fin p,‖∫x,uniph b (x j) ∂μ‖≤ρ):
    (Measure.pi (fun _:Fin n=>μ)).real {x:Rows n p|∃j,columnNorm x j ≤ sqrt ((n:ℝ)*(1-ρ))/b}≤
      p*exp (-(n:ℝ)*((1-ρ)/2)^2/16):=by
  let v:=(1-ρ)/2
  let T:=sqrt ((n:ℝ)*(1-ρ))/b
  have vn:0≤v:=by dsimp [v];linarith
  have vu:v≤1:=by dsimp [v];linarith
  have tn:0≤T:=by dsimp [T];positivity
  have vt:0≤(n:ℝ)*(1-ρ):=by exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have each(j:Fin p): (Measure.pi fun _:Fin n=>μ).real {x:Rows n p| columnNorm x j≤T} ≤exp (-(n:ℝ)*v^2/16):=by
    let f:=fun y:Vec p=>cos (b*y j)
    let m:=∫y,f y ∂μ
    have fm:Measurable f:=by unfold f;fun_prop
    have fa(y): |f y|≤1:=abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
    have it:Integrable f μ:=(integrable_const (μ:=μ) (1:ℝ)).mono' fm.aestronglyMeasurable (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using fa x))
    have boundm:|m|≤1:=by simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using norm_integral_le_of_norm_le_const (μ:=μ) (f:=f) (C:=1) (ae_of_all _ fun x=>by simpa only [Real.norm_eq_abs] using fa x)
    have mρ:m≤ρ:=cos_expect μ _ (measurable_pi_apply j) b ρ (gap j)
    have h:=bounded_sum_upper μ n (fun y=>f y-m) (fm.sub measurable_const)
      (fun y=>by change |f y-m|≤2; have H:=abs_le.mp (fa y);have I:=abs_le.mp boundm;apply abs_le.mpr;constructor <;>linarith only [H.1,H.2,I.1,I.2])
      (by rw [integral_sub it (integrable_const _)];simp [m]) v vn vu
    apply le_trans (measureReal_mono _) h
    intro x hx
    change columnNorm x j ≤T at hx
    have sq:=pow_le_pow_left₀ (sqrt_nonneg _) hx 2
    dsimp only [columnNorm,T] at sq
    rw [sq_sqrt (sum_nonneg (fun i _=>sq_nonneg _)),div_pow,sq_sqrt vt] at sq
    have sg:∑i:Fin n,b^2*(x i j)^2≤(n:ℝ)*(1-ρ):=by
      rw [←mul_sum,mul_comm];exact (le_div_iff₀ (sq_pos_of_pos bp)).1 sq
    have cc:=sum_le_sum (s:=univ) (fun (i:Fin n) _=> (Real.one_sub_sq_div_two_le_cos (x:=b*x i j)))
    simp only [mul_pow,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      ←sum_div] at cc
    change (n:ℝ)*v≤∑i,(f (x i)-m)
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp only [v,f]
    nlinarith only [cc,sg,mul_le_mul_of_nonneg_left mρ (Nat.cast_nonneg n)]
  have eq: {x:Rows n p|∃j,columnNorm x j≤T} = ⋃j:Fin p,{x:Rows n p|columnNorm x j≤T}:=by ext; simp
  change (Measure.pi (fun _:Fin n=>μ)).real {x:Rows n p|∃j,columnNorm x j≤T}≤_
  rw [eq]
  apply (measureReal_iUnion_fintype_le _).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun j _=>each j)
end SelfNormalized.EmpiricalJitterRoot
#print axioms SelfNormalized.EmpiricalJitterRoot.bad_energy
