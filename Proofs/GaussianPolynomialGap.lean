import PowerSumDensity
open Real Filter MeasureTheory ProbabilityTheory Set Finset
open scoped Topology ENNReal FourierTransform BigOperators Classical
noncomputable section
namespace SelfNormalized.GaussianPolynomialGap
open Occupancy Cramer PowerSumDensity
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

def lin {d:ℕ}(a:V d):V d→L[ℝ]ℝ:=∑i,a i • (ContinuousLinearMap.proj i:V d→L[ℝ]ℝ)
def phase {d:ℕ}(a:V d)(x:ℝ):ℝ:=∑i,a i*x^(i.val+1)
theorem lin_apply {d:ℕ}(a x:V d):lin a x=∑i,a i*x i:=by simp [lin,ContinuousLinearMap.sum_apply]
theorem sums_phi (d:ℕ)(a:V d):
 phi ((gaussianColumn d).map sums) (lin a)=(phi N01 (phase a))^d:=by
 have m:Measurable (@sums d):=by unfold sums;fun_prop
 have h:phi ((gaussianColumn d).map sums) (lin a)=phi (gaussianColumn d) (fun z=>∑i,phase a (z i)):=by
   dsimp [phi]
   have mc:Continuous (fun x:V d=>Complex.exp (((lin a x:ℝ):ℂ)*Complex.I)):=Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (lin a).continuous).mul continuous_const)
   rw [integral_map m.aemeasurable mc.aestronglyMeasurable]
   apply integral_congr_ae;refine ae_of_all _ fun z=>?_
   dsimp only; rw [lin_apply];unfold sums phase;simp_rw [Finset.mul_sum];rw [Finset.sum_comm]
 rw [h];change phi (Measure.pi _) _=_
 rw [independent_phases (fun _:Fin d=>N01) (fun _=>phase a)]
 simp
theorem far (d:ℕ)(dp:0<d):∃ b:ℝ,0<b ∧ ∀a:V d,b^2≤∑i,(a i)^2→‖phi N01 (phase a)‖≤1/2:=by
 let Q:=(gaussianColumn d).map sums
 letI:IsProbabilityMeasure Q:=isProbabilityMeasure_map (by unfold sums;fun_prop:Measurable (@sums d)).aemeasurable
 obtain ⟨r,H⟩:=ac_tail Q (density d) (show 0<(1/2:ℝ)^d by positivity)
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
 rw [show phi Q (lin a)=_ from sums_phi d a,norm_pow] at h
 by_contra hn
 have bad:=lt_of_not_ge hn
 exact (not_le_of_gt h) (pow_le_pow_left₀ (by norm_num) bad.le d)
end SelfNormalized.GaussianPolynomialGap
#print axioms SelfNormalized.GaussianPolynomialGap.far
