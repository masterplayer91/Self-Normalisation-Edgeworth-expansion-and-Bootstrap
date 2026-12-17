import ShellScatter
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification Experiments EmpiricalCube EmpiricalFrequency ShiftedInversion Cramer
variable {Ω:Type*}[MeasurableSpace Ω]{p a:ℕ}

theorem capped_row_bernoulli (μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→V p)(xm:Measurable X)
    (r:Ω→ℝ)(rm:Measurable r){h B M:ℝ}(hp:0<h)(hr:∀x,1≤r x ∧ h*r x≤B ∧ ‖X x‖≤r x)
    (er:(∫x,r x^2 ∂μ)≤M):
    μ.real {x|1<h*‖X x‖}≤h^2*M:=by
  have ir:Integrable (fun x=>r x^2) μ:=by
    apply (integrable_const (μ:=μ) ((B/h)^2)).mono' (rm.pow_const _).aestronglyMeasurable
    exact ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (zero_le_one.trans (hr x).1) ((le_div_iff₀ hp).2 (by simpa [mul_comm] using (hr x).2.1)) 2
  have v:=mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=fun x=>h^2*r x^2)
    (ae_of_all _ (fun x=>by positivity)) (ir.const_mul _) 1
  rw [one_mul,integral_const_mul] at v
  have inc:{x|1<h*‖X x‖}⊆{x|1≤h^2*r x^2}:=by
    intro x hx
    have b:1≤h*r x:=hx.le.trans (mul_le_mul_of_nonneg_left (hr x).2.2 hp.le)
    simpa only [mul_pow] using one_le_pow₀ (n:=2) b
  exact (measureReal_mono inc).trans (v.trans (mul_le_mul_of_nonneg_left er (sq_nonneg _)))

/-- Population and empirical rows share one envelope for every affine
centered degree-three fitted numerator. Its square and fourth radial prices
are fixed multiples of the original prices, independent of the original
fourth moment. -/
theorem cubic_row_inputs (μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→V p)(xm:Measurable X)
    (r:Ω→ℝ)(rm:Measurable r){h B M H:ℝ}(hp:0<h)(h1:h≤1)(Bp:0≤B)(Mp:0≤M)(Hp:0≤H)
    (hr:∀x,1≤r x ∧ h*r x≤B ∧ ‖X x‖≤r x)(er:(∫x,r x^2 ∂μ)≤M)
    (mean:∀j,∫x,X x j ∂μ=0)(inc:Fin a↪Fin p)(sg:V a)(su:∀j,|sg j|=1)(L:Fin a→V (faceCount p)→L[ℝ]ℝ)(bd:∀j,‖L j‖≤H):
    let C:=1+H*(2+B+M)
    let Y:=cubicAffine X (meanFaceCell μ X h) inc sg h L true
    Measurable Y ∧ (∀x,‖Y x‖≤C*r x) ∧ (∀j,∫x,Y x j ∂μ=0) ∧
    (∀j,MemLp (fun x=>Y x j) 2 μ) ∧ (∀j,(∫x,Y x j^2 ∂μ)≤C^2*M):=by
  intro C Y
  have rp(x):0≤r x:=zero_le_one.trans (hr x).1
  have rb(x):r x≤B/h:=(le_div_iff₀ hp).2 (by simpa [mul_comm] using (hr x).2.1)
  have ir(k:ℕ):Integrable (fun x=>r x^k) μ:=by
    apply (integrable_const (μ:=μ) ((B/h)^k)).mono' (rm.pow_const _).aestronglyMeasurable
    exact ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (rp x) _)];exact pow_le_pow_left₀ (rp x) (rb x) _
  have x4:Integrable (fun x=>‖X x‖^4) μ:=(ir 4).mono' (xm.norm.pow_const _).aestronglyMeasurable
    (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)];exact pow_le_pow_left₀ (norm_nonneg _) (hr x).2.2 _)
  let m:=meanFaceCell μ X h
  have c(x):‖faceCell true h (X x)‖≤1+r x^2:=(pi_norm_le_iff_of_nonneg (by nlinarith only [sq_nonneg (r x)])).2 fun i=>
    (faceCell_control hp.le (X x) i).trans (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (hr x).2.2 2) 1)
  have cb:‖m‖≤1+M:=by
    apply (pi_norm_le_iff_of_nonneg (by linarith only [Mp])).2;intro i
    change ‖∫x,faceCell true h (X x) i ∂μ‖≤_
    have v:=norm_integral_le_of_norm_le ((integrable_const (μ:=μ) (1:ℝ)).add (ir 2))
      (ae_of_all _ (fun x=>show ‖faceCell true h (X x) i‖≤1+r x^2 from (norm_le_pi_norm _ _).trans (c x)))
    change _≤∫x,1+r x^2 ∂μ at v
    rw [integral_add (integrable_const _) (ir 2),integral_const,measureReal_univ_eq_one,one_smul] at v;exact v.trans (by linarith only [er])
  have xpt(x)(j):‖X x j‖≤r x:=(norm_le_pi_norm _ _).trans (hr x).2.2
  have cp:0≤C:=by dsimp only [C];positivity
  have yf:Measurable Y:=cubic_affine_meas X xm _ inc sg h L true
  have bound(x):‖Y x‖≤C*r x:=by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg cp (rp x))).2;intro j
    change ‖sg j*X x (inc j)-h*L j (faceCell true h (X x)-m)‖≤_
    have op:‖L j (faceCell true h (X x)-m)‖≤H*(2+r x^2+M):=by
      apply ((L j).le_opNorm _).trans;apply mul_le_mul (bd j) _ (norm_nonneg _) Hp
      exact (norm_sub_le ..).trans (by linarith only [c x,cb])
    apply (norm_sub_le ..).trans;rw [norm_mul,norm_mul,Real.norm_eq_abs (sg j),su,one_mul,Real.norm_eq_abs h,abs_of_pos hp]
    have v:h*(2+r x^2+M)≤(2+B+M)*r x:=by
      nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0≤2+M by linarith only [Mp]),mul_le_mul_of_nonneg_right (hr x).2.1 (rp x),mul_le_mul_of_nonneg_left (hr x).1 (show 0≤2+M by linarith only [Mp])]
    dsimp only [C];nlinarith only [xpt x (inc j),mul_le_mul_of_nonneg_left op hp.le,mul_le_mul_of_nonneg_left v Hp]
  obtain ⟨ym,yi,yz,_⟩:=capped_face_moments μ X xm x4 hp.le
  have ci:Integrable (centeredFaceCell μ X h) μ:=by
    apply (integrable_const (μ:=μ) (2+(B/h)^2+M)).mono' ym.aestronglyMeasurable
    exact ae_of_all _ fun x=>(norm_sub_le ..).trans (by linarith only [c x,cb,pow_le_pow_left₀ (rp x) (rb x) 2])
  have ce:(∫x,centeredFaceCell μ X h x ∂μ)=0:=by
    ext j;exact (((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin (faceCount p)=>ℝ) j).integral_comp_comm ci).symm.trans (yz j))
  have ix(j):Integrable (fun x=>X x j) μ:=(integrable_const (μ:=μ) (B/h)).mono' (((measurable_pi_apply j).comp xm).aestronglyMeasurable)
    (ae_of_all _ fun x=>(xpt x j).trans (rb x))
  have ii(j):MemLp (fun x=>Y x j) 2 μ:=MemLp.of_bound (((measurable_pi_apply j).comp yf).aestronglyMeasurable) (C*(B/h))
    (ae_of_all _ fun x=>(norm_le_pi_norm _ _).trans ((bound x).trans (mul_le_mul_of_nonneg_left (rb x) cp)))
  refine ⟨yf,bound,?_,ii,?_⟩
  · intro j;change (∫x,sg j*X x (inc j)-h*(L j) (centeredFaceCell μ X h x) ∂μ)=0
    rw [integral_sub ((ix _).const_mul _) (((L j).integrable_comp ci).const_mul _),integral_const_mul,integral_const_mul,(L j).integral_comp_comm ci,ce,map_zero,mean,mul_zero,mul_zero,sub_zero]
  · intro j
    have bdj(x):Y x j^2≤C^2*r x^2:=by
      rw [←mul_pow,←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm _ _).trans (bound x)) _
    have v:=integral_mono (ii j).integrable_sq ((ir 2).const_mul (C^2)) bdj
    change _≤∫x,C^2*r x^2 ∂μ at v;rw [integral_const_mul] at v
    exact v.trans (mul_le_mul_of_nonneg_left er (sq_nonneg _))
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.cubic_row_inputs
