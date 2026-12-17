import RareOrthant

/-! Uniform lower bound on the probability of a mixed orthant.  The box uses
strictly interior endpoints, so it applies to open and closed faces alike. -/
noncomputable section
namespace SelfNormalized.RareGaussian
open MeasureTheory Set Real Matrix ProbabilityTheory
open scoped BigOperators
open SelfNormalized.Occupancy SelfNormalized.Specification SelfNormalized.WildFourier
variable {k : ℕ}

theorem orthant_lower (A R : Mat k) (fac : A*A.transpose=R)
    (rs : ∀ i j,R i j=R j i) {κ K : ℝ} (hk : 0<κ) (hK : 0<K)
    (lo : ∀ z, κ*var z ≤ GaussianOrthant.bil R z z)
    (hi : ∀ z, GaussianOrthant.bil R z z ≤ K*var z)
    (strict : Fin k→Bool) (t : Fin k→ℝ) {H : ℝ} (hH : 0≤H) (ht : ∀ i, |t i|≤H) :
    exp (-(κ⁻¹ * k*(H+2)^2)/2) / (sqrt (π/(K⁻¹/2)))^k ≤
      gaussianBoundary A (ProjectedSandwich.event strict t) 0 := by
  obtain ⟨iv,_,low,high⟩:=GaussianOrthant.covariance_precision_bounds R rs hk hK lo hi
  let E:=ProjectedSandwich.event strict t
  let C:Set (Fin k→ℝ):=Set.univ.pi fun i=>Icc (t i+1) (t i+2)
  let f := fun x : Fin k→ℝ => exp (-(GaussianOrthant.bil (R⁻¹:Mat k) x x)/2)
  let g := fun x : Fin k→ℝ => ∏ i, exp (-(K⁻¹/2)*(x i)^2)
  have ig : Integrable g := Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq (by positivity : 0<K⁻¹/2))
  have fg (y : Fin k→ℝ) : f y ≤ g y := by
    unfold f g; rw [←Real.exp_sum,←Finset.mul_sum];apply exp_le_exp.mpr;linarith [low y]
  have fm : Measurable f := by unfold f GaussianOrthant.bil;fun_prop
  have fi : Integrable f := ig.mono' fm.aestronglyMeasurable (ae_of_all _ fun y=>by
    rw [Real.norm_eq_abs,abs_of_pos (show 0<f y from exp_pos _)];exact fg y)
  have dp : 0<∫y,f y := integral_exp_pos fi
  have du : (∫y,f y)≤(sqrt (π/(K⁻¹/2)))^k := by
    apply (integral_mono fi ig fg).trans_eq
    unfold g
    rw [integral_fintype_prod_eq_pow (Fin k) (fun u:ℝ=>exp (-(K⁻¹/2)*u^2)),integral_gaussian]
    simp
  have ce : C ⊆ E := by
    intro x hx j; have l: t j+1≤x j := (hx j (Set.mem_univ j)).1
    cases b:strict j
    · exact (by linarith : t j ≤ x j)
    · exact (by linarith : t j < x j)
  have cm : MeasurableSet C := MeasurableSet.univ_pi fun i=>measurableSet_Icc
  have volC : (volume : Measure (Fin k→ℝ)).real C=1 := by
    unfold C Measure.real;rw [volume_pi_pi];norm_num [Real.volume_Icc]
  let b:=exp (-(κ⁻¹*k*(H+2)^2)/2)
  have bound (x : Fin k→ℝ) (hx:x∈C) : b ≤ f x := by
    have val (j:Fin k) : (x j)^2 ≤ (H+2)^2 := by
      have le: x j≤t j+2 := (hx j (Set.mem_univ j)).2
      have ge: t j+1≤x j := (hx j (Set.mem_univ j)).1
      have v:=abs_le.mp (ht j)
      nlinarith [mul_nonneg (by linarith : 0≤H+2-x j) (by linarith : 0≤H+2+x j)]
    have sum := Finset.sum_le_sum (s:=Finset.univ) fun j _=>val j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul] at sum
    apply exp_le_exp.mpr; have h:=mul_le_mul_of_nonneg_left sum (inv_nonneg.mpr hk.le)
    nlinarith [high x]
  have ic : IsFiniteMeasure (volume.restrict C) := ⟨by
    rw [Measure.restrict_apply_univ];unfold C;rw [volume_pi_pi];norm_num [Real.volume_Icc]⟩
  letI := ic
  have ib := setIntegral_mono_on (μ:=volume) (integrable_const (μ:=volume.restrict C) b) fi.integrableOn cm bound
  rw [integral_const,measureReal_restrict_apply_univ,volC,one_smul] at ib
  have mass : b ≤ ∫x in E,f x := ib.trans (setIntegral_mono_set fi.integrableOn
    (ae_of_all _ fun x=>(exp_pos _).le) (Filter.Eventually.of_forall ce))
  rw [PositiveScalar.gaussianBoundary_precision A (R⁻¹:Mat k) (by rw [fac];exact iv) _ (eventMeas' strict t)]
  exact div_le_div₀ (show 0≤ ∫x in E,f x from integral_nonneg fun _=>(exp_pos _).le) mass dp du

end SelfNormalized.RareGaussian
