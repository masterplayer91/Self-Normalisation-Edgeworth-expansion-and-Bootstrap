import Self_Normalized_Bootstrap
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.FixedDimension
open ShiftedInversion GaussianOrthant

/-- The exact gain of the constant shifted contour on a positive orthant. -/
theorem orthant_exp {k:ℕ} (t:Fin k→ℝ) :
    IntegrableOn (fun y:Fin k→ℝ=>exp (-(∑i,y i))) (orthant t) ∧
    (∫y in orthant t,exp (-(∑i,y i))) = exp (-(∑i,t i)) :=by
  classical
  let f(i:Fin k):ℝ→ℝ:=(Ici (t i)).indicator (fun x:ℝ=>exp (-x))
  have ms:MeasurableSet (orthant t):=by
    have e:orthant t=univ.pi (fun i=>Ici (t i)):=by ext x;simp [orthant];rfl
    rw [e];exact MeasurableSet.univ_pi fun _=>measurableSet_Ici
  have Fi(i:Fin k):Integrable (f i):= (integrable_indicator_iff measurableSet_Ici).mpr
    (integrableOn_Ici_iff_integrableOn_Ioi.mpr (integrableOn_exp_neg_Ioi _))
  have Fe (i:Fin k):(∫x,f i x)=exp (-(t i)):=by
    dsimp only [f];rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_exp_neg_Ioi]
  have id:(orthant t).indicator (fun y:Fin k→ℝ=>exp (-(∑i,y i)))=fun y=>∏i,f i (y i):=by
    funext y;by_cases hy:y∈orthant t
    · rw [indicator_of_mem hy,←Finset.sum_neg_distrib,exp_sum]
      apply Finset.prod_congr rfl;intro i _;unfold f;rw [indicator_of_mem (show y i∈Ici (t i) from hy i)]
    · rw [indicator_of_not_mem hy];symm
      change ¬∀i,t i≤y i at hy;push_neg at hy;obtain ⟨i,hi⟩:=hy
      exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_not_mem (not_le.mpr hi) _)
  constructor
  · apply (integrable_indicator_iff ms).mp;rw [id];exact Integrable.fintype_prod Fi
  · rw [←integral_indicator ms,id,integral_fintype_prod_eq_prod];simp_rw [Fe];rw [←exp_sum,Finset.sum_neg_distrib]

theorem polynomial_charge {v H:ℝ} (m:ℕ) (H0:0≤H) (hv:H≤1+v) :
    H^m*exp (-v)≤(m.factorial:ℝ)*exp 1 :=by
  have bound: H^m≤exp H*(m.factorial:ℝ):=(div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp H H0 m)
  calc H^m*exp (-v) ≤ (exp H*(m.factorial:ℝ))*exp (-v) :=mul_le_mul_of_nonneg_right bound (exp_pos _).le
       _ =(m.factorial:ℝ)*exp (H-v) :=by rw [sub_eq_add_neg,exp_add];ring
       _ ≤ _ :=mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _)

/-- A kernel-checked fixed-tilt inversion bound at any bandwidth. The transform
error may grow polynomially in the orthant thresholds; its integrated price
over that orthant is independent of the thresholds. -/
theorem fixed_tilt_inversion {k:ℕ} {Ω Λ:Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (ν:Measure Λ) [IsProbabilityMeasure ν]
    (w:Ω→ℝ) (v:Λ→ℝ) (X:Ω→V k) (Y:Λ→V k)
    (hw:Measurable w) (hv:Measurable v) (iw:Integrable w μ) (iv:Integrable v ν)
    (hx:Measurable X) (hy:Measurable Y) (t:V k) (strict:Fin k→Bool) (m:ℕ)
    {σ H b:ℝ} (hs:0<σ) (H0:0≤H) (hmax:H≤1+∑i,t i) (bp:0≤b)
    (im:Integrable (fun x=>w x*exp (ShiftedInversion.dot 1 (X x))) μ) (in_:Integrable (fun x=>v x*exp (ShiftedInversion.dot 1 (Y x))) ν)
    (fourier:(sqrt (2*π)*σ)⁻¹^k*(∫z,‖transform μ w X 1 (σ⁻¹ • z)-transform ν v Y 1 (σ⁻¹ • z)‖ ∂freq k) ≤ b*H^m) :
    let S:={y:V k | ∀i,if strict i then t i<y i else t i≤y i}
    |(∫y in S,density σ μ w X y)-(∫y in S,density σ ν v Y y)|≤exp (σ^2*k/2)*b*((m.factorial:ℝ)*exp 1) :=by
  intro S
  let f:=density σ μ w X;let g:=density σ ν v Y
  have fi:=smoothed_event_integrable hs μ w X hw iw hx
  have gi:=smoothed_event_integrable hs ν v Y hv iv hy
  have point (y:V k): |f y-g y|≤(exp (σ^2*k/2)*b*H^m)*exp (-(∑i,y i)):=by
    have I:=bandwidth_comparison hs μ ν w v X Y 1 y hw hv hx hy im in_
    have a:ShiftedInversion.dot 1 y=∑i,y i:=by simp [ShiftedInversion.dot]
    have aa:ShiftedInversion.dot (1:V k) 1=(k:ℝ):=by simp [ShiftedInversion.dot]
    rw [a,aa,exp_add] at I
    have h:=mul_le_mul_of_nonneg_left fourier (show 0≤exp (-(∑i,y i))*exp (σ^2*k/2) by positivity)
    dsimp [f,g];nlinarith only [I,h]
  have mf:MeasurableSet (orthant t):=by
    have e:orthant t=univ.pi (fun i=>Ici (t i)):=by ext x;simp [orthant];rfl
    rw [e];exact MeasurableSet.univ_pi fun _=>measurableSet_Ici
  change |(∫y in {y:V k|∀i,if strict i then t i<y i else t i≤y i},f y)-(∫y in {y:V k|∀i,if strict i then t i<y i else t i≤y i},g y)|≤_
  rw [mixed_density_integral,mixed_density_integral,←integral_sub fi.restrict gi.restrict]
  apply abs_integral_le_integral_abs.trans
  have G:=orthant_exp t
  apply (setIntegral_mono_on (fi.sub gi).abs.restrict (G.1.const_mul _) mf (fun y _=>point y)).trans
  rw [integral_const_mul,G.2]
  calc _ =(exp (σ^2*k/2)*b)*(H^m*exp (-(∑i,t i))):=by ring
       _ ≤ _:=mul_le_mul_of_nonneg_left (polynomial_charge m H0 hmax) (by positivity)
end SelfNormalized.FixedDimension
