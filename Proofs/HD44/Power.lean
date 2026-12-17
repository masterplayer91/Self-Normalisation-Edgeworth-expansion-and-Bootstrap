import Wild45.Gap
/- The Vandermonde and density argument of Wild45.Gap with the
   Gaussian input replaced by any absolutely continuous probability. -/
open Real Filter MeasureTheory ProbabilityTheory Set Finset
open scoped Topology ENNReal FourierTransform BigOperators Classical
noncomputable section
namespace HD44.Six.Power
open Wild45 (phi independent_phases phase lin lin_apply)
open Wild45.PowerSumDensity (V sums deriv)
variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (hac : μ ≪ volume)
abbrev col (μ : Measure ℝ) (d : ℕ) := Measure.pi fun _ : Fin d => μ
include hac in
theorem ac (d:ℕ):col μ d≪(volume:Measure (V d)):=by
 induction d with
 | zero=>
   have eq:col μ 0=(volume:Measure (V 0)):=by
     apply Measure.pi_eq;intro s _
     simp [volume_pi_pi]
   rw [eq]
 | succ d ih=>
   let E:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (d+1)=>ℝ) 0
   have a:=measurePreserving_piFinSuccAbove (fun _:Fin (d+1)=>μ) 0
   have b:=volume_preserving_piFinSuccAbove (fun _:Fin (d+1)=>ℝ) 0
   have eq₁:Measure.map E.symm (μ.prod (col μ d))=col μ (d+1):=(a.symm _).map_eq
   have eq₂:Measure.map E.symm ((volume:Measure ℝ).prod (volume:Measure (V d)))=volume:=(b.symm _).map_eq
   rw [←eq₁,←eq₂]
   exact (hac.prod ih).map E.symm.measurable

include hac in
theorem regular {d:ℕ}:∀ᵐ x:V d ∂col μ d,Function.Injective x:=by
 apply (ac μ hac d).ae_le
 have H(i j:Fin d):∀ᵐ x:V d ∂volume,x i=x j→i=j:=by
   by_cases h:i=j
   · exact ae_of_all _ fun _ _=>h
   let L:V d→ₗ[ℝ]ℝ:=(ContinuousLinearMap.proj i : V d→L[ℝ]ℝ).toLinearMap-(ContinuousLinearMap.proj j : V d→L[ℝ]ℝ).toLinearMap
   have proper:LinearMap.ker L≠⊤:=by
     intro z
     have e:Pi.single i (1:ℝ)∈LinearMap.ker L:=by rw [z];trivial
     change ((Pi.single i (1:ℝ):V d) i)-((Pi.single i (1:ℝ):V d) j)=(0:ℝ) at e
     simp [Pi.single_eq_of_ne (Ne.symm h)] at e
   have m:=Measure.addHaar_submodule (volume:Measure (V d)) _ proper
   have E:∀ᵐ x:V d ∂volume,x∉LinearMap.ker L:=by simpa only [ae_iff,Classical.not_not,Set.setOf_mem_eq] using m
   filter_upwards [E] with x hx
   intro e;exact (hx (show x∈LinearMap.ker L from sub_eq_zero.mpr e)).elim
 filter_upwards [ae_all_iff.mpr (fun i=>ae_all_iff.mpr (H i))] with x hx
 exact fun i j h=>hx i j h

include hac in
theorem density (d:ℕ):(col μ d).map sums≪(volume:Measure (V d)):=by
  let P:=col μ d
  let U:={x:V d|Function.Injective x}
  have reg:=regular μ hac (d:=d)
  have fm:Measurable (@sums d):=by unfold sums;fun_prop
  apply Measure.AbsolutelyContinuous.mk;intro A ma zeroA
  rw [Measure.map_apply fm ma]
  let W:=sums ⁻¹' A ∩ U
  have veq : W=ᵐ[P] sums ⁻¹' A := by
    filter_upwards [reg] with x hx
    exact propext ⟨fun hy=>hy.1,fun hy=>⟨hy,hx⟩⟩
  rw [←measure_congr veq]
  by_contra vP
  obtain ⟨x,hx,support⟩:=exists_mem_forall_mem_nhdsWithin_pos_measure (μ:=P) vP
  obtain ⟨e,der⟩:=deriv x hx.2
  let F:=der.toPartialHomeomorph sums
  have xo: x∈F.source:=der.mem_toPartialHomeomorph_source
  have pos: 0<P (F.source∩W) := support _ (inter_mem (mem_nhdsWithin_of_mem_nhds (F.open_source.mem_nhds xo)) self_mem_nhdsWithin)
  let Y:=A∩F.target∩(F.symm ⁻¹' U)
  have y0:(volume:Measure (V d)) Y=0:=measure_mono_null (fun _ hz=>hz.1.1) zeroA
  have invd : DifferentiableOn ℝ F.symm Y := by
    intro y hy
    obtain ⟨E,dy⟩:=deriv (F.symm y) hy.2
    have eD : HasFDerivAt F (E:(V d)→L[ℝ](V d)) (F.symm y) :=dy.hasFDerivAt
    exact (F.hasFDerivAt_symm hy.1.2 eD).differentiableAt.differentiableWithinAt
  have iz:=MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (volume:Measure (V d)) invd y0
  have acP : P ≪ (volume:Measure (V d)):=ac μ hac d
  apply pos.ne'
  apply acP
  apply measure_mono_null _ iz
  intro t ht
  refine ⟨F t,⟨⟨ht.2.1,F.map_source ht.1⟩,?_⟩,F.left_inv ht.1⟩
  change F.symm (F t)∈U;rw [F.left_inv ht.1];exact ht.2.2


private theorem ac_tail {d:ℕ} (η : Measure (V d)) [IsFiniteMeasure η] (hac : η≪volume)
    {ε:ℝ} (he:0<ε) : ∃ r:ℝ,∀ u:(V d)→L[ℝ]ℝ,r<‖u‖→‖phi η u‖<ε := by
  let g:=fun z:(V d)=>(((η.rnDeriv volume z).toReal:ℝ):ℂ)
  have rl:=tendsto_integral_exp_smul_cocompact g (volume:Measure (V d))
  have event := (Metric.tendsto_nhds.mp rl) ε he
  obtain ⟨r,hr⟩:=Metric.closedBall_compl_subset_of_mem_cocompact event (0:(V d)→L[ℝ]ℝ)
  let q:ℝ:=(2*π)⁻¹
  have qp : 0<q := by dsimp [q];positivity
  refine ⟨r/q,?_⟩
  intro u hu
  let v:(V d)→L[ℝ]ℝ := (-q) • u
  have vn: ‖v‖=q*‖u‖ := by
    change ‖(-q) • u‖ = _
    exact (norm_smul (-q) u).trans (by rw [Real.norm_eq_abs, abs_neg, abs_of_pos qp])
  have outside : v∈(Metric.closedBall (0:(V d)→L[ℝ]ℝ) r)ᶜ := by
    simp only [mem_compl_iff,Metric.mem_closedBall,dist_zero_right,vn,not_le]
    exact (div_lt_iff₀' qp).mp hu
  have h:=hr outside
  change dist (∫ z:(V d), 𝐞 (-(v z)) • g z ∂volume) 0 < ε at h
  rw [dist_zero_right] at h
  have eq : phi η u = ∫ z:(V d), 𝐞 (-(v z)) • g z ∂volume := by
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

theorem sums_phi (d:ℕ)(a:V d):
 phi ((col μ d).map sums) (lin a)=(phi μ (phase a))^d:=by
 have m:Measurable (@sums d):=by unfold sums;fun_prop
 have h:phi ((col μ d).map sums) (lin a)=phi (col μ d) (fun z=>∑i,phase a (z i)):=by
   dsimp [phi]
   have mc:Continuous (fun x:V d=>Complex.exp (((lin a x:ℝ):ℂ)*Complex.I)):=Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (lin a).continuous).mul continuous_const)
   rw [integral_map m.aemeasurable mc.aestronglyMeasurable]
   apply integral_congr_ae;refine ae_of_all _ fun z=>?_
   dsimp only; rw [lin_apply];unfold sums phase;simp_rw [Finset.mul_sum];rw [Finset.sum_comm]
 rw [h];change phi (Measure.pi _) _=_
 rw [independent_phases (fun _:Fin d=>μ) (fun _=>phase a)]
 simp
include hac in
theorem far (d:ℕ)(dp:0<d):∃ b:ℝ,0<b ∧ ∀a:V d,b^2≤∑i,(a i)^2→‖phi μ (phase a)‖≤1/2:=by
 let Q:=(col μ d).map sums
 letI:IsProbabilityMeasure Q:=isProbabilityMeasure_map (by unfold sums;fun_prop:Measurable (@sums d)).aemeasurable
 obtain ⟨r,H⟩:=ac_tail Q (density μ hac d) (show 0<(1/2:ℝ)^d by positivity)
 let R:=max 1 (r+1)
 have R0:0<R:=(by dsimp [R];positivity)
 refine ⟨sqrt d*R,by positivity,?_⟩
 intro a hi
 have bound(i:Fin d):|a i|≤‖lin a‖:=by
   have h:=(lin a).le_opNorm (Pi.single i (1:ℝ))
   simpa [lin_apply,Pi.single_apply,mul_ite,Real.norm_eq_abs,Pi.norm_single] using h
 have big:r<‖lin a‖:=by
   by_contra hn
   have bad:=le_of_not_gt hn
   have ub(i:Fin d):a i^2≤‖lin a‖^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (bound i) 2
   have h:=sum_le_sum (s:=Finset.univ) (fun i _=>ub i)
   simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
   rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)] at hi
   have lt:‖lin a‖<R:=by dsimp [R];linarith [le_max_right (1:ℝ) (r+1)]
   have sq:=pow_lt_pow_left₀ lt (norm_nonneg _) (by decide:2≠0)
   have cast:0<(d:ℝ):=by exact_mod_cast dp
   linarith [mul_lt_mul_of_pos_left sq cast]
 have h:=H (lin a) big
 rw [show phi Q (lin a)=_ from sums_phi μ d a,norm_pow] at h
 by_contra hn
 have bad:=lt_of_not_ge hn
 exact (not_le_of_gt h) (pow_le_pow_left₀ (by norm_num) bad.le d)


end HD44.Six.Power
