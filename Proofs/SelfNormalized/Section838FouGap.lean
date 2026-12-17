import SelfNormalized.Section838FouPhase

-- Absolute continuity of the multiplier implies the global cubic
-- characteristic deficit.  Self_Normalized_Bootstrap.lean 1841–1910,
-- 23626–24024 and Section830Damp.lean 18–25, with their original proofs.
set_option maxHeartbeats 3500000
noncomputable section
section
open MeasureTheory ProbabilityTheory Real Finset
namespace SelfNormalized.Cramer
variable {Ω : Type*} [MeasurableSpace Ω]
private theorem integrable_cos_phase {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) : Integrable (fun x => cos (f x)) μ :=
  (integrable_const (1:ℝ)).mono' ((continuous_cos.measurable.comp hf).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using abs_cos_le_one (f x))

private theorem integrable_sin_phase {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) : Integrable (fun x => sin (f x)) μ :=
  (integrable_const (1:ℝ)).mono' ((continuous_sin.measurable.comp hf).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using abs_sin_le_one (f x))

/-- Probability-space symmetrization, including the normalizing constant 1. -/
theorem deficit_identity (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f) :
    1-‖phi μ f‖^2 =
      ∫ z : Ω × Ω, 1 - cos (f z.1 - f z.2) ∂μ.prod μ := by
  have hz : Integrable (fun x => Complex.exp ((f x : ℂ)*Complex.I)) μ := by
    apply (integrable_const (1:ℝ)).mono' ((show Measurable (fun x => Complex.exp ((f x : ℂ) * Complex.I)) by fun_prop).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun x => by simp [Complex.norm_exp]
  have hr : (phi μ f).re = ∫ x, cos (f x) ∂μ := by
    simpa only [phi, RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] using (integral_re hz).symm
  have hi : (phi μ f).im = ∫ x, sin (f x) ∂μ := by
    simpa only [phi, RCLike.im_to_complex, Complex.exp_ofReal_mul_I_im] using (integral_im hz).symm
  have hc := integrable_cos_phase (μ:=μ) hf
  have hs := integrable_sin_phase (μ:=μ) hf
  simp_rw [cos_sub]
  rw [integral_sub (integrable_const (1:ℝ)) (show Integrable (fun z : Ω × Ω => cos (f z.1)*cos (f z.2) + sin (f z.1)*sin (f z.2)) (μ.prod μ) from (hc.mul_prod hc).add (hs.mul_prod hs)),
    integral_add (hc.mul_prod hc) (hs.mul_prod hs),
    integral_prod_mul (fun x => cos (f x)) (fun x => cos (f x)),
    integral_prod_mul (fun x => sin (f x)) (fun x => sin (f x)),Complex.sq_norm, Complex.normSq_apply, hr,hi]
  simp

private theorem sine_dilation (m : ℕ) (x : ℝ) : |sin (m*x)| ≤ m * |sin x| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul, sin_add]
    calc
      _ ≤ |sin (m*x)*cos x| + |cos (m*x)*sin x| := abs_add_le ..
      _ ≤ |sin (m*x)|+|sin x| := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
          (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
      _ ≤ _ := by linarith

private theorem cos_dilation (m : ℕ) (x : ℝ) :
    1-cos (m*x) ≤ (m:ℝ)^2 * (1-cos x) := by
  have ident (y : ℝ) : 1-cos (2*y) = 2*(sin y)^2 := by
    rw [cos_two_mul']; linarith [sin_sq_add_cos_sq y]
  have h := pow_le_pow_left₀ (abs_nonneg _) (sine_dilation m (x/2)) 2
  rw [mul_pow, sq_abs, sq_abs] at h
  have h₁ : 1-cos ((m:ℝ)*x) = 2*(sin ((m:ℝ)*(x/2)))^2 := by
    convert ident ((m:ℝ)*(x/2)) using 2; ring
  have h₂ : 1-cos x = 2*(sin (x/2))^2 := by
    convert ident (x/2) using 2; ring
  rw [h₁,h₂]
  nlinarith [h]

theorem characteristic_deficit_dilation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Measurable f) (m : ℕ) :
    1-‖phi μ (fun x => m * f x)‖^2 ≤ (m:ℝ)^2 * (1-‖phi μ f‖^2) := by
  rw [deficit_identity _ _ (by fun_prop : Measurable (fun x => (m:ℝ)*f x)), deficit_identity _ _ hf,
    ←integral_const_mul]
  have hi (g : Ω × Ω → ℝ) (hg : Measurable g) :
      Integrable (fun z => 1-cos (g z)) (μ.prod μ) :=
    (integrable_const _).sub (integrable_cos_phase hg)
  apply integral_mono (hi _ (by fun_prop)) ((hi _ (by fun_prop)).const_mul ((m:ℝ)^2))
  intro z
  change 1-cos ((m:ℝ)*f z.1-(m:ℝ)*f z.2) ≤ (m:ℝ)^2*(1-cos (f z.1-f z.2))
  rw [←mul_sub]
  exact cos_dilation m _


end SelfNormalized.Cramer
end
section
open MeasureTheory Real Set Polynomial Filter
open scoped BigOperators Topology
noncomputable section
namespace SelfNormalized.WildFitted
open SelfNormalized.Cramer

private theorem cubic_finite (a b c t:ℝ) (hn:a≠0 ∨ b≠0 ∨ c≠0) :
    {x | cubicPhase a b c x=t}.Finite := by
  let P:=C a * X + C b * X^2 + C c * X^3 - C t
  have hp : P≠0 := by
    intro h
    have ev (x:ℝ) : a*x+b*x^2+c*x^3-t=0 := by
      have v:=congrArg (Polynomial.eval x) h
      simpa [P] using v
    have v₀:=ev 0;have v₁:=ev 1;have v₂:=ev (-1);have v₃:=ev 2
    norm_num at v₀ v₁ v₂ v₃
    rcases hn with h|h|h <;> apply h <;> linarith
  apply (Polynomial.finite_setOf_isRoot hp).subset
  intro x hx
  change cubicPhase a b c x=t at hx
  change P.eval x=0
  simpa [P,cubicPhase] using sub_eq_zero.mpr hx

/-- Every nonconstant cubic phase of an absolutely continuous scalar law
has modulus strictly below one, including polynomials of degree one or two. -/
theorem cubic_nonalignment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (a b c:ℝ) (hn:a≠0 ∨ b≠0 ∨ c≠0) :
    ‖phi μ (cubicPhase a b c)‖ < 1 := by
  let f:=cubicPhase a b c
  have fm : Measurable f := by unfold f cubicPhase;fun_prop
  have yes (x:ℝ) : ∀ᵐ y ∂μ, cos (f x-f y)≠1 := by
    rw [ae_iff]
    apply hac
    apply Set.Countable.measure_zero
    apply (Set.countable_iUnion fun k : ℤ => (cubic_finite a b c (f x-k*(2*π)) hn).countable).mono
    intro y hy
    change ¬ (cos (f x-f y)≠1) at hy
    obtain ⟨k,hk⟩:=(Real.cos_eq_one_iff _).mp (not_ne_iff.mp hy)
    exact mem_iUnion.mpr ⟨k,show f y=f x-(k:ℝ)*(2*π) by linarith⟩
  have mh : Measurable (fun v:ℝ×ℝ=>cos (f v.1-f v.2)) :=
    measurable_cos.comp ((fm.comp measurable_fst).sub (fm.comp measurable_snd))
  have pos : ∀ᵐ v:ℝ×ℝ ∂μ.prod μ, cos (f v.1-f v.2)≠1 := by
    have es : MeasurableSet {v : ℝ×ℝ | cos (f v.1-f v.2) ≠ 1} := (measurableSet_eq_fun mh (measurable_const (a:=(1:ℝ)))).compl
    exact (Measure.ae_prod_iff_ae_ae (p:=fun v:ℝ×ℝ=>cos (f v.1-f v.2)≠1) es).mpr (ae_of_all _ yes)
  let h:=fun v:ℝ×ℝ => 1-cos (f v.1-f v.2)
  have hnn (v):0≤h v := sub_nonneg.mpr (cos_le_one _)
  have hi : Integrable h (μ.prod μ):= (integrable_const (μ:=μ.prod μ) (2:ℝ)).mono'
    (measurable_const.sub mh).aestronglyMeasurable (ae_of_all _ fun v=>by
      change |h v|≤2;rw [abs_of_nonneg (hnn v)];dsimp [h];linarith [neg_one_le_cos (f v.1-f v.2)])
  have ip : 0<∫ v,h v ∂μ.prod μ := by
    have nn : 0≤∫ v,h v ∂μ.prod μ := MeasureTheory.integral_nonneg hnn
    apply lt_of_le_of_ne nn
    intro hz
    have hzero:=(integral_eq_zero_iff_of_nonneg hnn hi).mp hz.symm
    obtain ⟨v,hw,hv⟩:= (hzero.and pos).exists
    change 1-cos (f v.1-f v.2)=0 at hw
    exact hv (by linarith)
  have d:= deficit_identity μ f fm
  change 1-‖phi μ f‖^2=∫ v,h v ∂μ.prod μ at d
  change ‖phi μ f‖<1
  nlinarith [sq_nonneg (‖phi μ f‖-1)]
/-- The strict gap is uniform simultaneously in the three coefficients on
every compact nonzero frequency set. -/
theorem cubic_annulus (μ : Measure ℝ) [IsProbabilityMeasure μ] (hac : μ≪volume)
    (K : Set (ℝ×ℝ×ℝ)) (hk : IsCompact K) (h0 : (0:ℝ×ℝ×ℝ) ∉ K) :
    ∃ ρ : ℝ, 0≤ρ ∧ ρ<1 ∧ ∀ z∈K, ‖phi μ (cubicPhase z.1 z.2.1 z.2.2)‖≤ρ := by
  by_cases hne : K.Nonempty
  · let F:=fun (z:ℝ×ℝ×ℝ) (w:ℝ) => Complex.exp ((cubicPhase z.1 z.2.1 z.2.2 w:ℂ)*Complex.I)
    have hcts: Continuous (fun z:ℝ×ℝ×ℝ =>phi μ (cubicPhase z.1 z.2.1 z.2.2)) := by
      apply continuous_of_dominated (bound:=fun _=>(1:ℝ)) (F:=F)
      · intro z;apply Measurable.aestronglyMeasurable;unfold F cubicPhase;fun_prop
      · intro z;exact ae_of_all _ fun w=>(Complex.norm_exp_ofReal_mul_I _).le
      · exact integrable_const _
      · exact ae_of_all _ fun w=>by unfold F cubicPhase;fun_prop
    obtain ⟨z,hz,hmax⟩ := hk.exists_isMaxOn hne hcts.norm.continuousOn
    have tc : z.1≠0 ∨ z.2.1≠0 ∨ z.2.2≠0 := by
      by_contra! eq
      have zz : z=0 := Prod.ext eq.1 (Prod.ext eq.2.1 eq.2.2)
      exact h0 (zz ▸ hz)
    exact ⟨_,norm_nonneg _,cubic_nonalignment μ hac _ _ _ tc,fun _ h=>hmax h⟩
  · exact ⟨0,le_rfl,zero_lt_one,fun z hz=>False.elim (hne ⟨z,hz⟩)⟩
end SelfNormalized.WildFitted
end
end

section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace SelfNormalized.WildFitted

abbrev Triple := ℝ×ℝ×ℝ
def powerSums (x:Triple) : Triple :=
  (x.1+x.2.1+x.2.2, x.1^2+x.2.1^2+x.2.2^2, x.1^3+x.2.1^3+x.2.2^3)
def regularTriple (x:Triple) : Prop := x.1≠x.2.1 ∧ x.1≠x.2.2 ∧ x.2.1≠x.2.2

private theorem cubic_strict_equiv (x:Triple) (reg:regularTriple x) :
    ∃ e : Triple ≃L[ℝ] Triple, HasStrictFDerivAt powerSums (e:Triple→L[ℝ]Triple) x := by
  let A:=ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)
  let B:Triple→L[ℝ]ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ))
  let C:Triple→L[ℝ]ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ))
  let L (f:Triple→L[ℝ]ℝ):= f x • f+f x • f
  let U (f:Triple→L[ℝ]ℝ):= (f x*f x) • f+f x • L f
  let D:Triple→L[ℝ]Triple := (A+B+C).prod ((L A+L B+L C).prod (U A+U B+U C))
  have hf (f:Triple→L[ℝ]ℝ) : HasStrictFDerivAt f f x := f.hasStrictFDerivAt
  have h2 (f:Triple→L[ℝ]ℝ) : HasStrictFDerivAt (fun y=>f y*f y) (L f) x :=
    (hf f).mul (hf f)
  have h3 (f:Triple→L[ℝ]ℝ) : HasStrictFDerivAt (fun y=>f y*f y*f y) (U f) x :=
    (h2 f).mul (hf f)
  have deriv : HasStrictFDerivAt powerSums D x := by
    have v:=(((hf A).add (hf B)).add (hf C)).prodMk
      ((((h2 A).add (h2 B)).add (h2 C)).prodMk (((h3 A).add (h3 B)).add (h3 C)))
    convert v using 1
    ext y <;> simp [powerSums,A,B,C,pow_succ]
  have inj : Function.Injective D := by
    apply (LinearMap.ker_eq_bot (f:=D.toLinearMap)).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y he
    change D y=0 at he
    obtain ⟨a,b,c⟩:=x
    obtain ⟨u,v,w⟩:=y
    change a≠b ∧ a≠c ∧ b≠c at reg
    have h₁:=congrArg Prod.fst he;have h₂:=congrArg (fun z:Triple=>z.2.1) he;have h₃:=congrArg (fun z:Triple=>z.2.2) he
    simp [D,A,B,C,L,U,smul_eq_mul] at h₁ h₂ h₃
    have hu : (a-b)*(a-c)*u=0 := by linear_combination b*c*h₁-(b+c)*h₂/2+h₃/3
    have hv : (b-a)*(b-c)*v=0 := by linear_combination a*c*h₁-(a+c)*h₂/2+h₃/3
    have zu := (mul_eq_zero.mp hu).resolve_left (mul_ne_zero (sub_ne_zero.mpr reg.1) (sub_ne_zero.mpr reg.2.1))
    have zv := (mul_eq_zero.mp hv).resolve_left (mul_ne_zero (sub_ne_zero.mpr reg.1.symm) (sub_ne_zero.mpr reg.2.2))
    have zw : w=0 := by linarith
    simp [zu,zv,zw]
  let e:=LinearEquiv.ofBijective D.toLinearMap ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  refine ⟨e.toContinuousLinearEquiv,?_⟩
  convert deriv using 1

private theorem regular_open : IsOpen {x:Triple | regularTriple x} := by
  have a:Continuous (fun x:Triple=>x.1) := continuous_fst
  have b:Continuous (fun x:Triple=>x.2.1) := continuous_fst.comp continuous_snd
  have c:Continuous (fun x:Triple=>x.2.2) := continuous_snd.comp continuous_snd
  exact (isOpen_ne_fun a b).inter ((isOpen_ne_fun a c).inter (isOpen_ne_fun b c))

private theorem three_regular (μ : Measure ℝ) [IsProbabilityMeasure μ] (hac:μ≪volume) :
    ∀ᵐ x:Triple ∂μ.prod (μ.prod μ), regularTriple x := by
  have neq (a:ℝ) : ∀ᵐ b ∂μ,a≠b := by
    rw [ae_iff];apply hac;apply le_antisymm _ (zero_le _)
    apply le_trans (measure_mono (t:={a}) _)
    · simp
    · intro x hx;change ¬a≠x at hx;exact (not_ne_iff.mp hx).symm
  apply (Measure.ae_prod_iff_ae_ae regular_open.measurableSet).mpr
  exact ae_of_all _ fun a=>by
    have es : MeasurableSet {z:ℝ×ℝ | regularTriple (a,z)} :=
      regular_open.measurableSet.preimage (measurable_const.prodMk measurable_id)
    apply (Measure.ae_prod_iff_ae_ae es).mpr
    filter_upwards [neq a] with b hab
    filter_upwards [neq a,neq b] with c hac hbc
    exact ⟨hab,hac,hbc⟩

/-- The threefold sum of independent cubic moment-curve draws has a Lebesgue
density. A positive-mass preimage of a null set would possess a regular support
point, and hence an inverse chart on which that same preimage is null. -/
theorem powerSums_density (μ:Measure ℝ) [IsProbabilityMeasure μ] (hac: μ≪volume) :
    (μ.prod (μ.prod μ)).map powerSums ≪ volume := by
  let P:=μ.prod (μ.prod μ)
  let U:={x:Triple|regularTriple x}
  have reg:=three_regular μ hac
  have fm:Measurable powerSums := by unfold powerSums;fun_prop
  apply Measure.AbsolutelyContinuous.mk;intro A ma zeroA
  rw [Measure.map_apply fm ma]
  let V:=powerSums ⁻¹' A ∩ U
  have veq : V=ᵐ[P] powerSums ⁻¹' A := by
    filter_upwards [reg] with x hx
    exact propext ⟨fun hy=>hy.1,fun hy=>⟨hy,hx⟩⟩
  rw [←measure_congr veq]
  by_contra vP
  obtain ⟨x,hx,support⟩:=exists_mem_forall_mem_nhdsWithin_pos_measure (μ:=P) vP
  obtain ⟨e,deriv⟩:=cubic_strict_equiv x hx.2
  let F:=deriv.toPartialHomeomorph powerSums
  have xo: x∈F.source:=deriv.mem_toPartialHomeomorph_source
  have pos: 0<P (F.source∩V) := support _ (inter_mem (mem_nhdsWithin_of_mem_nhds (F.open_source.mem_nhds xo)) self_mem_nhdsWithin)
  let Y:=A∩F.target∩(F.symm ⁻¹' U)
  have y0:(volume:Measure Triple) Y=0:=measure_mono_null (fun _ hz=>hz.1.1) zeroA
  have invd : DifferentiableOn ℝ F.symm Y := by
    intro y hy
    obtain ⟨E,dy⟩:=cubic_strict_equiv (F.symm y) hy.2
    have eD : HasFDerivAt F (E:Triple→L[ℝ]Triple) (F.symm y) :=dy.hasFDerivAt
    exact (F.hasFDerivAt_symm hy.1.2 eD).differentiableAt.differentiableWithinAt
  letI : (volume:Measure (ℝ×ℝ)).IsAddHaarMeasure :=(inferInstance : ((volume:Measure ℝ).prod (volume:Measure ℝ)).IsAddHaarMeasure)
  letI : (volume:Measure Triple).IsAddHaarMeasure :=(inferInstance : ((volume:Measure ℝ).prod (volume:Measure (ℝ×ℝ))).IsAddHaarMeasure)
  have iz:=MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (volume:Measure Triple) invd y0
  have acP : P ≪ (volume:Measure Triple):=hac.prod (hac.prod hac)
  apply pos.ne'
  apply acP
  apply measure_mono_null _ iz
  intro t ht
  refine ⟨F t,⟨⟨ht.2.1,F.map_source ht.1⟩,?_⟩,F.left_inv ht.1⟩
  change F.symm (F t)∈U;rw [F.left_inv ht.1];exact ht.2.2

theorem powerSums_component (μ : Measure ℝ) [IsProbabilityMeasure μ] (hac : μ≪volume) :
    ∃ η : Measure Triple, η ≤ (μ.prod (μ.prod μ)).map powerSums ∧ η≠0 ∧ η≪volume := by
  let Q:=(μ.prod (μ.prod μ)).map powerSums
  haveI : IsProbabilityMeasure Q:=isProbabilityMeasure_map (by unfold powerSums;fun_prop : Measurable powerSums).aemeasurable
  exact ⟨Q,le_rfl,NeZero.ne Q,powerSums_density μ hac⟩
end SelfNormalized.WildFitted
end
end

section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal FourierTransform
noncomputable section
namespace SelfNormalized.WildFitted
open SelfNormalized.Cramer

private def lin (a b c:ℝ):Triple→L[ℝ]ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)+
  b • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)))+
  c • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)))

private theorem ac_tail (η : Measure Triple) [IsFiniteMeasure η] (hac : η≪volume)
    {ε:ℝ} (he:0<ε) : ∃ r:ℝ,∀ u:Triple→L[ℝ]ℝ,r<‖u‖→‖phi η u‖<ε := by
  letI : (volume:Measure (ℝ×ℝ)).IsAddHaarMeasure := (inferInstance : ((volume:Measure ℝ).prod (volume:Measure ℝ)).IsAddHaarMeasure)
  letI : (volume:Measure Triple).IsAddHaarMeasure := (inferInstance : ((volume:Measure ℝ).prod (volume:Measure (ℝ×ℝ))).IsAddHaarMeasure)
  let g:=fun z:Triple=>(((η.rnDeriv volume z).toReal:ℝ):ℂ)
  have rl:=tendsto_integral_exp_smul_cocompact g (volume:Measure Triple)
  have event := (Metric.tendsto_nhds.mp rl) ε he
  obtain ⟨r,hr⟩:=Metric.closedBall_compl_subset_of_mem_cocompact event (0:Triple→L[ℝ]ℝ)
  let q:ℝ:=(2*π)⁻¹
  have qp : 0<q := by dsimp [q];positivity
  refine ⟨r/q,?_⟩
  intro u hu
  let v:Triple→L[ℝ]ℝ := (-q) • u
  have vn: ‖v‖=q*‖u‖ := by
    change ‖(-q) • u‖ = _
    exact (norm_smul (-q) u).trans (by rw [Real.norm_eq_abs, abs_neg, abs_of_pos qp])
  have outside : v∈(Metric.closedBall (0:Triple→L[ℝ]ℝ) r)ᶜ := by
    simp only [mem_compl_iff,Metric.mem_closedBall,dist_zero_right,vn,not_le]
    exact (div_lt_iff₀' qp).mp hu
  have h:=hr outside
  change dist (∫ z:Triple, 𝐞 (-(v z)) • g z ∂volume) 0 < ε at h
  rw [dist_zero_right] at h
  have eq : phi η u = ∫ z:Triple, 𝐞 (-(v z)) • g z ∂volume := by
    unfold phi
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq η volume hac]
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv ..) (Measure.rnDeriv_lt_top ..)]
    apply integral_congr_ae;exact ae_of_all _ fun z=>by
      have alg : 2*π*(-(v z))=u z := by change 2*π*(-(-q*(u z)))=u z; dsimp [q];field_simp
      change (η.rnDeriv volume z).toReal • Complex.exp (((u z):ℂ)*Complex.I) = 𝐞 (-(v z)) • g z
      rw [Circle.smul_def,Real.fourierChar_apply',alg,Circle.coe_exp]
      change _=Complex.exp (_*Complex.I) * _
      rw [Complex.real_smul];dsimp [g];ring
  rwa [eq]

private theorem cube_phi (μ:Measure ℝ) [IsProbabilityMeasure μ] (a b c:ℝ) :
    phi ((μ.prod (μ.prod μ)).map powerSums) (lin a b c) =
     (phi μ (cubicPhase a b c))^3 := by
  have m : Measurable powerSums := by unfold powerSums;fun_prop
  unfold phi
  have mc : Continuous (fun z:Triple => Complex.exp (((lin a b c z:ℝ):ℂ)*Complex.I)) := Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (lin a b c).continuous).mul continuous_const)
  rw [integral_map m.aemeasurable mc.aestronglyMeasurable]
  let f:=fun x:ℝ=>Complex.exp ((cubicPhase a b c x:ℂ)*Complex.I)
  have e (z:Triple) : Complex.exp (((lin a b c (powerSums z):ℝ):ℂ)*Complex.I)=
      f z.1*(f z.2.1*f z.2.2) := by
    have r : lin a b c (powerSums z)=cubicPhase a b c z.1+
        (cubicPhase a b c z.2.1+cubicPhase a b c z.2.2) := by
      simp [lin,powerSums,cubicPhase];ring
    simp only [r,Complex.ofReal_add,add_mul,Complex.exp_add,f]
  simp_rw [e]
  rw [integral_prod_mul f (fun z:ℝ×ℝ=>f z.1*f z.2),integral_prod_mul f f]
  change (∫ x,f x ∂μ)*((∫ x,f x ∂μ)*(∫ x,f x ∂μ))=(∫ x,f x ∂μ)^3
  ring

/-- The cubic characteristic function actually vanishes at infinity in the
three-dimensional coefficient space, even though the one-draw vector lives on a curve. -/
theorem cubic_frequency_vanishes (μ:Measure ℝ) [IsProbabilityMeasure μ] (hac: μ≪volume) :
    ∀ ε:ℝ, 0<ε → ∃ r:ℝ,0<r ∧ ∀ a b c:ℝ, r≤max |a| (max |b| |c|) →
      ‖phi μ (cubicPhase a b c)‖ < ε := by
  intro ε ep
  let Q:=(μ.prod (μ.prod μ)).map powerSums
  haveI : IsProbabilityMeasure Q:=isProbabilityMeasure_map (by unfold powerSums;fun_prop : Measurable powerSums).aemeasurable
  obtain ⟨r,h⟩:=ac_tail Q (powerSums_density μ hac) (pow_pos ep 3)
  refine ⟨max 1 (r+1),by positivity,?_⟩
  intro a b c large
  let u:=lin a b c
  have na: |a| ≤ ‖u‖ := by simpa [u,lin,Prod.norm_def] using u.le_opNorm (1,0,0)
  have nb: |b| ≤ ‖u‖ := by simpa [u,lin,Prod.norm_def] using u.le_opNorm (0,1,0)
  have nc: |c| ≤ ‖u‖ := by simpa [u,lin,Prod.norm_def] using u.le_opNorm (0,0,1)
  have upper : max |a| (max |b| |c|)≤‖u‖ := max_le na (max_le nb nc)
  have t:=h u (by linarith [le_max_right (1:ℝ) (r+1)])
  rw [show phi Q u=(phi μ (cubicPhase a b c))^3 from cube_phi μ a b c,norm_pow] at t
  by_contra! bad
  exact (not_le_of_gt t) (pow_le_pow_left₀ ep.le bad 3)

/-- High-frequency specialisation for assembling the all-frequency gap. -/
theorem cubic_far (μ : Measure ℝ) [IsProbabilityMeasure μ] (hac: μ≪volume) :
    ∃ r ρ:ℝ, 0<r ∧ 0≤ρ ∧ ρ<1 ∧ ∀ a b c:ℝ, r≤max |a| (max |b| |c|) →
        ‖phi μ (cubicPhase a b c)‖≤ρ := by
  obtain ⟨r,rp,h⟩:=cubic_frequency_vanishes μ hac (1/2) (by norm_num)
  exact ⟨r,1/2,rp,by norm_num,by norm_num,fun a b c s=>(h a b c s).le⟩
end SelfNormalized.WildFitted
end
end

section
open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
namespace SelfNormalized.WildFitted
open SelfNormalized.Cramer

private theorem cubic_outside_unit (μ:Measure ℝ) [IsProbabilityMeasure μ] (hac:μ≪volume) :
    ∃ ρ:ℝ, 0≤ρ ∧ ρ<1 ∧ ∀ a b c:ℝ, 1≤a^2+b^2+c^2 →
    ‖phi μ (cubicPhase a b c)‖≤ρ := by
  obtain ⟨r,ρ,hr,hρ,gρ,hfar⟩:=cubic_far μ hac
  let K := Metric.closedBall (0:Triple) r \ Metric.ball 0 (1/2:ℝ)
  have hk : IsCompact K := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have h0 : (0:Triple)∉K := by simp [K]
  obtain ⟨γ,hγ,gγ,hann⟩:=cubic_annulus μ hac K hk h0
  refine ⟨max ρ γ,le_trans hρ (le_max_left ..),max_lt gρ gγ,?_⟩
  intro a b c hs
  by_cases hh:r≤max |a| (max |b| |c|)
  · exact (hfar _ _ _ hh).trans (le_max_left ..)
  have hl : 1/2≤max |a| (max |b| |c|) := by
    by_contra! h
    have hsq (x:ℝ) (hh:|x|<1/2) : x^2≤1/4 := by
      nlinarith [sq_abs x,mul_nonneg (show 0≤1/2-|x| by linarith) (show 0≤1/2+|x| by positivity)]
    have ha:=hsq a ((le_max_left ..).trans_lt h)
    have hb:=hsq b (((le_max_left ..).trans (le_max_right ..)).trans_lt h)
    have hc:=hsq c (((le_max_right ..).trans (le_max_right ..)).trans_lt h)
    linarith
  have hm : (a,b,c)∈K := by
    simpa only [K,Set.mem_diff,Metric.mem_closedBall,Metric.mem_ball,dist_zero_right,Prod.norm_def, Real.norm_eq_abs,not_lt] using
      And.intro (le_of_not_ge hh) hl
  exact (hann _ hm).trans (le_max_right ..)

/-- An absolutely continuous real probability law has a uniform quadratic
characteristic deficit along all cubic phases. The same constant applies to every
fitted design and tilt. No scalar moments are required by this Fourier estimate. -/
theorem cubic_uniform_gap (μ:Measure ℝ) [IsProbabilityMeasure μ] (hac:μ≪volume) :
    ∃ δ:ℝ,0<δ ∧ ∀ a b c:ℝ,
      δ*min 1 (a^2+b^2+c^2) ≤ 1-‖phi μ (cubicPhase a b c)‖^2 := by
  obtain ⟨ρ,hr,hr1,hout⟩:=cubic_outside_unit μ hac
  have gp : 0<1-ρ^2 := by nlinarith [mul_pos (sub_pos.mpr hr1) (show 0<1+ρ by linarith)]
  refine ⟨(1-ρ^2)/4,by positivity,?_⟩
  intro a b c
  let S:=a^2+b^2+c^2
  have S0: 0≤S := by dsimp [S];positivity
  let u:=‖phi μ (cubicPhase a b c)‖
  have norm1 : u≤1 := by
    have d := norm_integral_le_of_norm_le (μ:=μ) (f:=fun x=>Complex.exp ((cubicPhase a b c x:ℂ)*Complex.I)) (integrable_const (μ:=μ) (1:ℝ)) (ae_of_all _ fun x=>(Complex.norm_exp_ofReal_mul_I _).le)
    simpa [u,phi] using d
  have D : 0≤1-u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr norm1) (show 0≤1+u by dsimp [u];positivity)]
  change _*min 1 S≤1-u^2
  by_cases hs:1≤S
  · have h := hout a b c hs
    rw [min_eq_left hs]
    have hn : 0≤u := norm_nonneg _
    change u≤ρ at h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤ρ+u by linarith)]
  rw [min_eq_right (le_of_not_ge hs)]
  rcases eq_or_lt_of_le S0 with he|sp
  · rw [←he,mul_zero];exact D
  let t:=√S
  have tp:0<t:=Real.sqrt_pos.2 sp
  have t2:t^2=S:=Real.sq_sqrt S0
  have t1:t≤1:= by nlinarith [lt_of_not_ge hs,tp,t2]
  let m:ℕ:=⌈1/t⌉₊
  have ml : 1≤(m:ℝ)*t := (div_le_iff₀ tp).mp (Nat.le_ceil _)
  have mr : (m:ℝ)*t≤2 := by
    have h: (m:ℝ)<1/t+1 := Nat.ceil_lt_add_one (by positivity)
    have hh:=mul_lt_mul_of_pos_right h tp
    rw [add_mul,div_mul_cancel₀ _ tp.ne',one_mul] at hh
    linarith
  have ss : ((m:ℝ)*t)^2=(m:ℝ)^2*S := by rw [mul_pow,t2]
  have esc : 1≤((m:ℝ)*a)^2+((m:ℝ)*b)^2+((m:ℝ)*c)^2 := by
    have h:1≤((m:ℝ)*t)^2 := by nlinarith [sq_nonneg ((m:ℝ)*t-1)]
    rw [ss] at h
    dsimp [S] at h
    nlinarith
  have sf : phi μ (fun x=> (m:ℝ)*cubicPhase a b c x)=phi μ (cubicPhase (m*a) (m*b) (m*c)) := by
    congr 1
    funext x
    unfold cubicPhase
    ring
  have high:=hout _ _ _ esc
  have hd:=characteristic_deficit_dilation μ (cubicPhase a b c) (by unfold cubicPhase;fun_prop) m
  rw [sf] at hd
  have hnorm:=norm_nonneg (phi μ (cubicPhase (m*a) (m*b) (m*c)))
  have low: 1-ρ^2≤(m:ℝ)^2*(1-u^2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr high) (add_nonneg hr hnorm)]
  have bound: (m:ℝ)^2*S ≤ 4 := by
    rw [←ss];nlinarith [mul_nonneg (sub_nonneg.mpr mr) (show 0≤2+(m:ℝ)*t by linarith)]
  have lo:=mul_le_mul_of_nonneg_right low S0
  have up:= mul_le_mul_of_nonneg_right bound D
  have combined := lo.trans (by simpa only [mul_right_comm] using up : (m:ℝ)^2*(1-u^2)*S≤4*(1-u^2))
  calc (1-ρ^2)/4*S = ((1-ρ^2)*S)/4 := by ring
       _ ≤ 1-u^2 := (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by simpa [mul_comm] using combined)
end SelfNormalized.WildFitted
end
end

namespace OrdinaryWildThreeHalves.EvenFit.One.Refit
open MeasureTheory
open SelfNormalized.Cramer (phi)
open SelfNormalized.WildFitted (cubicPhase cubic_uniform_gap)
variable {ν:ProbabilityMeasure ℝ}
theorem cubic_gap (hac:(ν:Measure ℝ)≪volume) :
    ∃d:ℝ,0<d ∧ Gap3 ν d := by
  obtain ⟨c,cp,gap⟩:=cubic_uniform_gap (ν:Measure ℝ) hac
  refine ⟨c/2,by positivity,?_⟩
  intro u v w
  have h:= (mul_le_mul_of_nonneg_left (min_le_min_left (1:ℝ)
    (show u^2≤u^2+v^2+w^2 by nlinarith [sq_nonneg v,sq_nonneg w])) cp.le).trans (gap u v w)
  nlinarith only [h,sq_nonneg (1-‖phi (ν:Measure ℝ) (cubicPhase u v w)‖)]

#print axioms cubic_gap
end OrdinaryWildThreeHalves.EvenFit.One.Refit
