import RawCubeDesmoothing
import CompactShiftedScore

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal
noncomputable section
set_option maxHeartbeats 1200000
namespace SelfNormalized.EmpiricalPrepivot
open EmpiricalOrdinary EmpiricalOrdinary.AnyBand ShapeInverse OrdinaryCLT

/-- Lipschitz control over all translates of every Borel set for a genuinely
noised sum of bounded lift blocks, using only a finite frequency annulus.
The noise degree is arbitrary. The bound is uniform over the Borel set,
the data-generating row law, the sampling sizes and the place of the shift. -/
theorem finite_band_set_translations (ord:ℕ) {k:ℕ} [NeZero k] (G:ℕ) (kg:k+1<G)
    {b ρ α τ B:ℝ} (bp:0<b) (r0:0≤ρ) (r1:ρ<1) (ap:0<α) (tp:0<τ) (Bp:0<B) :
    ∃C:ℝ,0≤C ∧ ∀(n:ℕ)(m:Fin G→ℕ)(μ:Measure (EV k))[IsProbabilityMeasure μ]{h:ℝ},
    0<h→(n:ℝ)*h^2=1→(∀i,α*(n:ℝ)≤(m i:ℝ))→(∀i,m i≤n)→2*b≤(n:ℝ)^(ord+1)→
    (∀ᵐx ∂μ,∀i,|x i|≤B)→(∀i,∫x,x i ∂μ=0)→
    (∀w:EV k,b≤‖w‖→‖w‖≤(n:ℝ)^(ord+1)→‖charFun μ w‖≤ρ)→
    let ν:=fun i=>noised (groupLaw μ (m i) h) (τ/(n:ℝ)^ord)
    let P:=sumGroups ν
    ∀A:Set (EV k),MeasurableSet A→∀v w:EV k,
    |P.real {x|v+x∈A}-P.real {x|w+x∈A}|≤C*‖v-w‖ := by
  obtain ⟨D,d0,de⟩:=labelled_real_density (p:=k) ord 2 G kg bp r0 r1 ap tp Bp
  let C:=D*∫x:EV k,decay (k+1) x
  have cn:0≤C:=mul_nonneg d0 (integral_nonneg fun y=>(decay_pos _ _).le)
  refine ⟨C,cn,?_⟩
  intro n m μ inst h hp sc ml mu win cap cen gap ν P A am v w
  obtain ⟨d,ds,_,_,_,id,der⟩:=de n m μ hp sc ml mu win cap cen gap
  let c:ℝ:=(2*Real.pi)⁻¹
  have cp:0<c:=by dsimp [c];positivity
  have c1:c≤1:=by dsimp [c];rw [inv_le_one₀ (by positivity)];linarith [Real.two_le_pi]
  let Z:={u:EV k|c⁻¹ • u∈A}
  let W:=fun _:ℕ=>D
  have bnd(j:ℕ)(j2:j≤2)(x:EV k):(1+‖x‖)^(k+1)*‖iteratedFDeriv ℝ j d x‖≤D:=by
    have v:=der x j j2
    rw [decay,←div_eq_mul_inv,le_div_iff₀ (by positivity)] at v
    simpa only [mul_comm] using v
  have ch:=shift_all (Nat.lt_succ_self k) (r:=1) Z ds W (fun _ _=>d0) bnd
  have iz:Integrable (decay (k+1) : EV k→ℝ) := by
    simpa only [sub_zero] using decay_integrable (volume:Measure (EV k)) (k+1)
      (by simp [EV]:Module.finrank ℝ (EV k)<k+1) 0
  have di:Integrable (fun x:EV k=>‖iteratedFDeriv ℝ 1 d x‖) := by
    apply (iz.const_mul D).mono' (ds.continuous_iteratedFDeriv (by norm_num : (1:WithTop ℕ∞)≤2)).norm.aestronglyMeasurable
    exact ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using der x 1 (by decide))
  have b1(z:EV k):‖fderiv ℝ (shiftIntegral Z d) z‖≤C:=by
    have b:=shift_norm (Nat.lt_succ_self k) (r:=1) Z ds W (fun _ _=>d0) bnd z
    have nd : ‖iteratedFDeriv ℝ 1 (shiftIntegral Z d) z‖=‖fderiv ℝ (shiftIntegral Z d) z‖ := by
      simpa only [iteratedFDerivWithin_univ,fderivWithin_univ] using
        norm_iteratedFDerivWithin_one (𝕜:=ℝ) (x:=z) (shiftIntegral Z d) uniqueDiffWithinAt_univ
    rw [nd] at b
    exact b.trans ((integral_mono di (iz.const_mul D) (fun x=>der x 1 (by decide))).trans_eq (integral_const_mul ..))
  have L := (convex_univ (𝕜:=ℝ) (E:=EV k)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _=>(ch.1.differentiable (by norm_num) z)) (fun z _=>b1 z)
    (Set.mem_univ (-(c • w))) (Set.mem_univ (-(c • v)))
  rw [translated_density_mass P c cp d id A am v,translated_density_mass P c cp d id A am w]
  change |shiftIntegral Z d (-(c • v))-shiftIntegral Z d (-(c • w))|≤_
  rw [Real.norm_eq_abs,neg_sub_neg,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos cp,norm_sub_rev w v] at L
  exact L.trans (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using mul_le_mul_of_nonneg_right c1 (norm_nonneg (v-w))) cn)

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.finite_band_set_translations
