import QuadraticRowLoads
open MeasureTheory Real Complex Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion ProjectionDisk

theorem real_load {k Ω}(W:Ω→V k)(h:ℝ)(ξ:V k)(x:Ω):
    src W h ξ x=(h*linLoad W 1 x:ℝ)+(h*linLoad W ξ x:ℝ)*Complex.I:=by
  unfold src contourLoad linLoad contour
  simp only [Pi.one_apply,one_mul,ofReal_one,ofReal_mul,ofReal_sum,Finset.mul_sum,Finset.sum_mul,
    add_mul,Finset.sum_add_distrib,mul_add];ring_nf
  try simp [mul_comm,mul_left_comm,mul_assoc,Finset.mul_sum,Finset.sum_mul]

theorem physical_integrable {k Ω}[MeasurableSpace Ω](μ:Measure Ω)
    (X D:Ω→V k)(sg h:ℝ)(ix:∀j,Integrable (fun x=>X x j) μ)(id':∀j,Integrable (fun x=>D x j) μ):
    ∀j,Integrable (fun x=>physicalRow X D sg h x j) μ:=fun j=>((ix j).const_mul sg).add ((id' j).const_mul h)

theorem physical_center {k Ω}[MeasurableSpace Ω](μ:Measure Ω)(X D:Ω→V k)(sg h:ℝ)
    (ix:∀j,Integrable (fun x=>X x j) μ)(id':∀j,Integrable (fun x=>D x j) μ)
    (xc:∀j,∫x,X x j ∂μ=0)(dc:∀j,∫x,D x j ∂μ=0):
    ∀j,∫x,physicalRow X D sg h x j ∂μ=0:=by
  intro j;unfold physicalRow;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [integral_add ((ix j).const_mul _) ((id' j).const_mul _),integral_const_mul,integral_const_mul,xc,dc];ring

theorem physical_real_center {k Ω}[MeasurableSpace Ω](μ:Measure Ω)(X D:Ω→V k)(sg h:ℝ)
    (ix:∀j,Integrable (fun x=>X x j) μ)(id':∀j,Integrable (fun x=>D x j) μ)
    (xc:∀j,∫x,X x j ∂μ=0)(dc:∀j,∫x,D x j ∂μ=0):
    ∫x,h*linLoad (physicalRow X D sg h) 1 x ∂μ=0:=by
  have i:=physical_integrable μ X D sg h ix id'
  have c:=physical_center μ X D sg h ix id' xc dc
  unfold linLoad;simp only [Pi.one_apply,one_mul,integral_const_mul,integral_finset_sum _ (fun j _=>i j),c,sum_const_zero,mul_zero]

theorem real_load_bound {k Ω}(W:Ω→V k)(x:Ω): |linLoad W 1 x|≤(k:ℝ)*‖W x‖:=by
  unfold linLoad;simp only [Pi.one_apply,one_mul];apply (abs_sum_le_sum_abs ..).trans
  exact (sum_le_sum (fun j _=>by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (W x) j)).trans_eq (by simp)

theorem physical_tilt_facts {k Ω}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (X D:Ω→V k)(xm:Measurable X)(dm:Measurable D)(r:Ω→ℝ)(rm:Measurable r)
    (sg h:ℝ)(u:|sg|=1)(hp:0≤h){J B M:ℝ}(jp:0≤J)(bp:0≤B)
    (bd:∀x,0≤r x ∧ h*r x≤B)(xb:∀x,‖X x‖≤r x)(db:∀x,‖D x‖≤J*r x^2)
    (n:ℕ)(mom:(n:ℝ)*(∫x,(h*r x)^2 ∂μ)≤M):
    let W:=physicalRow X D sg h
    let f:=fun x=>h*linLoad W 1 x
    let C:=(k:ℝ)*(1+J*B)
    Measurable W ∧ Measurable f ∧ (∀x,|f x|≤C*B) ∧ (n:ℝ)*(∫x,f x^2 ∂μ)≤C^2*M:=by
  intro W f C
  have wm:Measurable W:=by dsimp only [W,physicalRow];exact (xm.const_smul (sg:ℝ)).add (dm.const_smul (h:ℝ))
  have fm:Measurable f:=measurable_const.mul (Finset.measurable_sum _ (fun j _=>measurable_const.mul ((measurable_pi_apply j).comp wm)))
  have cp:0≤C:=by dsimp [C];positivity
  have fp(x):|f x|≤C*(h*r x):=by
    change |h*linLoad W 1 x|≤_;rw [abs_mul,abs_of_nonneg hp]
    have w:‖W x‖≤r x+h*(J*(r x)^2):=by
      apply (norm_add_le ..).trans;rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,u,one_mul,abs_of_nonneg hp]
      exact add_le_add (xb x) (mul_le_mul_of_nonneg_left (db x) hp)
    have m:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) k)) hp
    have l:=mul_le_mul_of_nonneg_left (bd x).2 (show 0≤(k:ℝ)*h*r x*J by have rr:0≤r x:=(bd x).1;positivity)
    have fac:=mul_le_mul_of_nonneg_left (real_load_bound W x) hp
    dsimp only [C];nlinarith only [m,l,fac]
  have ub(x):|f x|≤C*B:=(fp x).trans (mul_le_mul_of_nonneg_left (bd x).2 cp)
  have t x:0≤h*r x:=mul_nonneg hp (bd x).1
  have ik:Integrable (fun x=>(h*r x)^2) μ:=(integrable_const (μ:=μ) (B^2)).mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
    (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (t x) (bd x).2 2)
  have if':Integrable (fun x=>f x^2) μ:=(integrable_const (μ:=μ) ((C*B)^2)).mono' (fm.pow_const _).aestronglyMeasurable
    (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs (f x)];exact pow_le_pow_left₀ (abs_nonneg _) (ub x) 2)
  have m:=integral_mono if' (ik.const_mul (C^2)) (fun x=> by simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (fp x) 2)
  rw [integral_const_mul] at m
  refine ⟨wm,fm,ub,?_⟩
  exact (mul_le_mul_of_nonneg_left m (Nat.cast_nonneg n)).trans ((mul_left_comm ..).le.trans (mul_le_mul_of_nonneg_left mom (sq_nonneg C)))

theorem physical_nfold_load {k Ω}[MeasurableSpace Ω](μ:Measure Ω)(W:Ω→V k)(n:ℕ)(ξ:V k):
    let h:=(sqrt (n:ℝ))⁻¹
    (∫x,Complex.exp (contourLoad W 1 ξ x/(sqrt n:ℝ)) ∂μ)^n=
      (tiltRow μ (fun x=>h*linLoad W 1 x) W n ξ)^n:=by
  intro h;apply congrArg (fun q:ℂ=>q^n);unfold tiltRow;apply integral_congr_ae;apply ae_of_all;intro x
  have eq:=real_load W h ξ x
  dsimp only [src,h] at eq
  apply congrArg Complex.exp
  change contourLoad W 1 ξ x/(sqrt (n:ℝ):ℂ)=((h*linLoad W 1 x:ℝ):ℂ)+((linLoad W ξ x/sqrt n:ℝ):ℂ)*Complex.I
  rw [div_eq_inv_mul,←Complex.ofReal_inv,eq];dsimp [h];push_cast;ring

#print axioms physical_tilt_facts
end SelfNormalized.EmpiricalCube
