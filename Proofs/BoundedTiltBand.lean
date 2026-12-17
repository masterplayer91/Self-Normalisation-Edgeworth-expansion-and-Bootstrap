import PairedCentralBand
import ScalarDamping
open MeasureTheory Real Complex ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.EmpiricalCube
open CutProjection Cramer

/-- Positive lower density survives an arbitrary bounded tilt of a row. -/
theorem bounded_tilt_comparison {Ω:Type*}[MeasurableSpace Ω] (μ:Measure Ω)[IsProbabilityMeasure μ]
    (f g:Ω→ℝ)(fm:Measurable f)(gm:Measurable g){H:ℝ}(hp:0≤H)(fb:∀x,|f x|≤H):
    let Z:=∫x,Real.exp (f x) ∂μ
    let θ:=μ.withDensity (fun x=>ENNReal.ofReal (likelihood μ f x))
    (∫x,Complex.exp ((f x:ℂ)+(g x:ℂ)*Complex.I) ∂μ)=(Z:ℂ)*phi θ g ∧
    Real.exp (-2*H)*(1-‖phi μ g‖)≤1-‖phi θ g‖:=by
  intro Z θ
  obtain ⟨wm,wi,wn,_,_⟩:=normalized_tilt μ f fm H hp fb
  have ie:Integrable (fun x=>Real.exp (f x)) μ:=(integrable_const (μ:=μ) (Real.exp H)).mono' fm.exp.aestronglyMeasurable
    (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)];exact exp_le_exp.mpr ((le_abs_self _).trans (fb x)))
  have zp:0<Z:=integral_exp_pos ie
  have ze:Z≤Real.exp H:=by
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using (integral_mono ie (integrable_const (μ:=μ) (Real.exp H)) (fun x=>exp_le_exp.mpr ((le_abs_self _).trans (fb x))))
  have wi1:(∫x,likelihood μ f x ∂μ)=1:=by
    have nz:(∫x,Real.exp (f x) ∂μ)≠0:=zp.ne'
    simp [likelihood,integral_div,nz]
  have lb(x):Real.exp (-2*H) ≤likelihood μ f x:=by
    change _≤Real.exp (f x)/Z
    apply (le_div_iff₀ zp).mpr
    apply (mul_le_mul_of_nonneg_left ze (Real.exp_pos _).le).trans
    rw [←Real.exp_add];apply exp_le_exp.mpr;linarith only [(abs_le.mp (fb x)).1]
  constructor
  · unfold phi;dsimp only [θ];rw [integral_withDensity_eq_integral_toReal_smul wm.ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top),←integral_const_mul]
    apply integral_congr_ae;apply ae_of_all;intro x
    dsimp only
    rw [ENNReal.toReal_ofReal (wn x),Complex.real_smul,Complex.exp_add,←Complex.ofReal_exp]
    unfold likelihood;change _=(Z:ℂ)*((↑(Real.exp (f x)/Z):ℂ)*_)
    have nz:(Z:ℂ)≠0:=by exact_mod_cast zp.ne'
    push_cast;field_simp [nz]
  · exact WildFitted.tilt_preserves_deficit μ _ g wm gm wi wi1 (Real.exp_pos _).le lb

/-- Unit real tilt, a scalar projection, and a finite annulus alone give
the complete iid Fourier plateau for a bounded truncated row. -/
theorem scalar_row_plateau {Ω:Type*}[MeasurableSpace Ω] (μ:Measure Ω)[IsProbabilityMeasure μ]
    (f v:Ω→ℝ)(fm:Measurable f)(vm:Measurable v){H b D ρ:ℝ}(hp:0≤H)(fb:∀x,|f x|≤H)
    (bp:0<b)(d2:2*b≤D)(r0:0≤ρ)(r1:ρ<1)
    (ann:∀t:ℝ,b≤|t|→|t|≤D→‖phi μ (fun x=>t*v x)‖≤ρ)
    (n:ℕ)(hn:0<n)(s:ℝ)(sv:|s|≤D*sqrt n):
    let Z:=∫x,Real.exp (f x) ∂μ
    let τ:=1-Real.exp (-2*H)*(1-ρ)
    ‖(∫x,Complex.exp ((f x:ℂ)+(((s/sqrt n)*v x:ℝ):ℂ)*Complex.I) ∂μ)^n‖≤
      Z^n*Real.exp (-((1-τ^2)/(8*b^2))*min (s^2) (n*b^2)):=by
  intro Z τ
  let θ:=μ.withDensity (fun x=>ENNReal.ofReal (likelihood μ f x))
  letI : IsProbabilityMeasure θ:=(normalized_tilt μ f fm H hp fb).2.2.2.1
  let ν:=θ.map v
  letI : IsProbabilityMeasure ν:=isProbabilityMeasure_map vm.aemeasurable
  have cfe(t:ℝ):charFun ν t=phi θ (fun x=>t*v x):=by
    dsimp only [ν];rw [charFun_apply_real,integral_map vm.aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop)]
    unfold phi;apply integral_congr_ae;apply ae_of_all;intro x;push_cast;ring_nf
  have annτ(t:ℝ)(h:b≤|t|)(l:|t|≤D):‖charFun ν t‖≤τ:=by
    rw [cfe];dsimp [τ]
    have e:=(bounded_tilt_comparison μ f (fun x=>t*v x) fm (measurable_const.mul vm) hp fb).2
    have w:=mul_le_mul_of_nonneg_left (sub_le_sub_left (ann t h l) 1) (Real.exp_pos (-2*H)).le
    change _≤1-‖phi θ (fun x=>t*v x)‖ at e
    linarith only [w,e]
  have tt:τ<1:=by dsimp [τ];linarith only [mul_pos (Real.exp_pos (-2*H)) (sub_pos.mpr r1)]
  have tr:0≤τ:=by
    dsimp [τ];apply sub_nonneg.mpr
    apply le_trans (mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (by linarith : -2*H≤0)) (sub_nonneg.mpr r1.le))
    linarith
  have cf:=EmpiricalBand.scalar_finite_damping ν n hn b D τ bp d2 tr tt annτ s sv
  have sm:Measurable (fun x:Fin n→ℝ=>(∑i,x i)/sqrt n):=by fun_prop
  have se:charFun (EmpiricalBand.sumLaw ν n) s=(charFun ν (s/sqrt n))^n:=by
    rw [charFun_apply_real,EmpiricalBand.sumLaw,integral_map sm.aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop)]
    let g:=fun y:ℝ=>(s/sqrt n)*y
    have ref:=Cramer.independent_phases (ι:=Fin n) (X:=fun _=>ℝ) (fun _=>ν) (fun _=>g)
    have r:phi ν g=charFun ν (s/sqrt n):=by rw [charFun_apply_real];unfold phi g;congr 1;funext x;push_cast;ring_nf
    simp only [r,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at ref
    rw [←ref];unfold phi;apply integral_congr_ae;apply ae_of_all;intro x
    dsimp only [g];rw [←Finset.mul_sum];push_cast;ring_nf
  rw [se,cfe] at cf
  rw [(bounded_tilt_comparison μ f _ fm (measurable_const.mul vm) hp fb).1,mul_pow,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun _=>(Real.exp_pos _).le))]
  exact mul_le_mul_of_nonneg_left cf (by positivity)

#print axioms scalar_row_plateau
end SelfNormalized.EmpiricalCube
