import ScalarMarked
open MeasureTheory Real Set
open scoped ENNReal BigOperators
noncomputable section
namespace SelfNormalized.ScalarMarked
open SelfNormalized.CutProjection
/-- The original-probability bound after cancelling the likelihood denominator.
The only analytic inputs are one tilted interval bound and the three separate
normalized real-source bounds (zero, plus, minus). -/
theorem compensated_original {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (f g:Ω→ℝ) (fm:Measurable f) (gm:Measurable g) {a K L U:ℝ} (ap:0<a) (up:0≤U) (scale:a*K≤L)
    {C G:ℝ} (cp:0≤C) (bound:∀x,|a*f x|≤C) (gB:∀x,|g x|≤G) (k l:ℕ) (x b d:ℝ) :
    let θ:=fun y=>a*f y
    let ν:=μ.withDensity (fun y=>ENNReal.ofReal (likelihood μ θ y))
    (∀v:ℝ,(array ν l).real {z | v≤rowsum f z ∧ rowsum f z≤v+1/a} ≤ U) →
    ((∫ y,exp (θ y-d) ∂μ)^l≤2) →
    (∀u∈({L,-L}:Set ℝ),(∫ y,exp (θ y+u*g y-d) ∂μ)^k≤2) →
    ((array μ k).prod (array μ l)).real
        {z | b≤|rowsum g z.1| ∧ x-K*|rowsum g z.1|≤rowsum f z.1+rowsum f z.2} ≤
      8*((1-exp (-1))⁻¹*U)*exp (-((L-a*K)*b))*exp ((k+l:ℕ)*d-a*x) := by
  intro θ ν win zero shift
  let Z:=∫ y,exp (θ y) ∂μ
  have tm :Measurable θ := measurable_const.mul fm
  letI : IsProbabilityMeasure ν := (normalized_tilt μ θ tm C cp bound).2.2.2.1
  letI : IsProbabilityMeasure (array ν k) := Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (array μ k) := Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (array μ l) := Measure.pi.instIsProbabilityMeasure _
  have zm : Integrable (fun y=>exp (θ y)) μ := (integrable_const (μ:=μ) (exp C)).mono' tm.exp.aestronglyMeasurable
    (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)];exact exp_le_exp.mpr (abs_le.mp (bound x)).2)
  have zp : 0<Z := integral_exp_pos zm
  have vm : Measurable (rowsum (m:=k) g) := Finset.measurable_sum _ fun i _=>gm.comp (measurable_pi_apply i)
  have vb (y:Fin k→Ω) : |rowsum g y|≤k*G := (Finset.abs_sum_le_sum_abs ..).trans (by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin k) _=>gB (y i)))
  have integ (h:(Fin k→Ω)→ℝ) (mh:Measurable h) (bh:∀y,h y≤|L| *(k*G)) : Integrable (fun y=>exp (h y)) (array ν k) :=
    (integrable_const (μ:=array ν k) (exp (|L| *(k*G)))).mono' mh.exp.aestronglyMeasurable
      (ae_of_all _ fun y=>by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)];exact exp_le_exp.mpr (bh y))
  have ip (u:ℝ) (eu:|u|=|L|) : Integrable (fun y=>exp (u*rowsum g y)) (array ν k) :=
    integ _ (measurable_const.mul vm) (fun y=>(le_abs_self _).trans (by rw [abs_mul,eu];gcongr;exact vb y))
  have ia : Integrable (fun y=>exp (L*|rowsum g y|)) (array ν k) :=
    integ _ (measurable_const.mul vm.abs) (fun y=>(le_abs_self _).trans (by rw [abs_mul,abs_abs];gcongr;exact vb y))
  let S:=∫ y,exp (L*|rowsum g y|) ∂(array ν k)
  have Sl : S≤(∫ y,exp (L*rowsum g y) ∂(array ν k))+(∫ y,exp (-L*rowsum g y) ∂(array ν k)) := by
    rw [←integral_add (ip _ rfl) (ip _ (abs_neg _))]
    apply integral_mono ia ((ip _ rfl).add (ip _ (abs_neg _)));intro y
    change exp (L*|rowsum g y|)≤_+_
    rcases le_or_gt 0 (rowsum g y) with H|H
    · rw [abs_of_nonneg H];linarith [exp_pos (-L*rowsum g y)]
    · rw [abs_of_nonpos H.le];simp only [mul_neg,neg_mul];linarith [exp_pos (L*rowsum g y)]
  have E (u:ℝ) (hu:u∈({L,-L}:Set ℝ)) : Z^(k+l)*(∫ y,exp (u*rowsum g y) ∂(array ν k))≤4*exp ((k+l:ℕ)*d) := by
    have h:=ScalarNormalizer.compensate μ θ tm cp bound (fun y=>u*g y) d k l zero (shift u hu)
    simpa only [rowsum,Finset.mul_sum,Z,ν,array] using h
  have add:=add_le_add (E L (by simp)) (E (-L) (by simp))
  have cc : Z^(k+l)*S≤8*exp ((k+l:ℕ)*d) := by
    have w:=mul_le_mul_of_nonneg_left Sl (pow_nonneg zp.le (k+l));rw [mul_add] at w;linarith
  have C1 : 0≤(1-exp (-1))⁻¹*U := mul_nonneg (inv_nonneg.mpr (by linarith [exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)<0)])) up
  have C2 : 0≤((1-exp (-1))⁻¹*U)*exp (-((L-a*K)*b)) := mul_nonneg C1 (exp_pos _).le
  have h:=original_bound μ f g fm gm ap up scale cp bound k l x b win
  dsimp only at h
  rw [←ofReal_integral_eq_lintegral_ofReal ia (ae_of_all _ fun _=>(exp_pos _).le)] at h
  have realb:=ENNReal.toReal_mono (by finiteness) h
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le (pow_nonneg zp.le _)),ENNReal.toReal_ofReal C2,
    ENNReal.toReal_ofReal (integral_nonneg (fun _=>(exp_pos _).le))] at realb
  change (ENNReal.ofReal (exp (a*x)/Z^(k+l))).toReal*_≤_*S at realb
  rw [ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le (pow_nonneg zp.le _))] at realb
  rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos zp (k+l))] at realb
  rw [exp_sub,mul_div_assoc',le_div_iff₀ (exp_pos _)]
  let M:=((array μ k).prod (array μ l)).real {z | b≤|rowsum g z.1| ∧ x-K*|rowsum g z.1|≤rowsum f z.1+rowsum f z.2}
  change M*exp (a*x)≤_
  change exp (a*x)*M≤_ at realb
  nlinarith [mul_le_mul_of_nonneg_left cc C2]
end SelfNormalized.ScalarMarked
end
