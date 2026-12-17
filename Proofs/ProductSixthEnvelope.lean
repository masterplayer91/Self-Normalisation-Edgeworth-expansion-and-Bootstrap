import PrepivotQuarticWindows
import RetainedSixthBudget
import KernelPrimitive
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.BootstrapInterpolation
open Experiments Specification EmpiricalEndpoint EmpiricalReservoir EmpiricalMoments SharpArbitraryMarks PositiveScalar

def productEnvelope {p:ℕ}(z:Vec p×Vec p):ℝ:=1+‖z.1‖+‖z.2‖
theorem product_envelope_one {p:ℕ}(z:Vec p×Vec p):1≤productEnvelope z:=by unfold productEnvelope;linarith only [norm_nonneg z.1,norm_nonneg z.2]
theorem product_envelope_meas (p:ℕ):Measurable (productEnvelope (p:=p)):=by unfold productEnvelope;fun_prop

private theorem column_moment {p:ℕ}(k:ℕ):
    momentBound (⟨Occupancy.gaussianColumn p,inferInstance⟩:RowLaw p) k (gaussianAbsolute k):=by
  intro i
  have pr:=EmpiricalMoments.projection_preserves (n:=p) normalRef i
  have ms:Measurable (fun x:ℝ=>|x|^(k:ℝ)):=by fun_prop
  have ig:=gaussian_real_power (Nat.cast_nonneg (α:=ℝ) k)
  have eq:(∫x:Vec p,|x i|^(k:ℝ) ∂Occupancy.gaussianColumn p)=gaussianAbsolute k:=by
    have m:=integral_map (μ:=Occupancy.gaussianColumn p) pr.measurable.aemeasurable ms.aestronglyMeasurable
    rw [pr.map_eq] at m;exact m.symm
  exact ⟨(pr.integrable_comp ms.aestronglyMeasurable).2 ig,eq.le⟩

private theorem sumPower_bound (a b:ℝ)(ap:0≤a)(bp:0≤b)(k:ℕ):
    (1+a+b)^k≤3^k*(1+a^k+b^k):=by
  let m:=max 1 (max a b)
  have m1:1≤m:=le_max_left ..;have ma:a≤m:=(le_max_left ..).trans (le_max_right ..)
  have mb:b≤m:=(le_max_right ..).trans (le_max_right ..)
  have z:=pow_le_pow_left₀ (show 0≤1+a+b by positivity) (show 1+a+b≤3*m by linarith) k
  rw [mul_pow] at z
  apply z.trans (mul_le_mul_of_nonneg_left _ (by positivity))
  dsimp only [m]
  rcases le_total a b with u|v
  · rw [max_eq_right u];rcases le_total 1 b with y|y
    · rw [max_eq_right y];linarith [pow_nonneg ap k]
    · rw [max_eq_left y,one_pow];linarith [pow_nonneg ap k,pow_nonneg bp k]
  · rw [max_eq_left v];rcases le_total 1 a with y|y
    · rw [max_eq_right y];linarith [pow_nonneg bp k]
    · rw [max_eq_left y,one_pow];linarith [pow_nonneg ap k,pow_nonneg bp k]

private theorem product_power {p:ℕ}[NeZero p](P:RowLaw p)(k:ℕ){M:ℝ}(mom:momentBound P k M):
    let μ:=(P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)
    Integrable (fun z=>productEnvelope z^k) μ ∧
    (∫z, productEnvelope z^k ∂μ)≤3^k*(1+(p:ℝ)*M+p*gaussianAbsolute k):=by
  intro μ
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  obtain ⟨a,b⟩:=norm_moment P (Nat.cast_nonneg (α:=ℝ) k) mom
  obtain ⟨c,d⟩:=norm_moment (⟨Occupancy.gaussianColumn p,inferInstance⟩:RowLaw p) (Nat.cast_nonneg (α:=ℝ) k) (column_moment k)
  simp only [rpow_natCast] at a b c d
  let I:=fun z:Vec p×Vec p=>1+‖z.1‖^k+‖z.2‖^k
  have i₁: Integrable (fun z:Vec p×Vec p=>‖z.1‖^k) μ:=by simpa only [mul_one] using a.mul_prod (integrable_const (μ:=Occupancy.gaussianColumn p) (1:ℝ))
  have i₂: Integrable (fun z:Vec p×Vec p=>‖z.2‖^k) μ:=by simpa only [one_mul] using (integrable_const (μ:=(P:Measure (Vec p))) (1:ℝ)).mul_prod c
  have iI:Integrable I μ:=((integrable_const (1:ℝ)).add i₁).add i₂
  have e₁ : (∫z:Vec p×Vec p,‖z.1‖^k ∂μ)=∫x:Vec p,‖x‖^k ∂(P:Measure (Vec p)):=by
    simpa only [mul_one,integral_const,measureReal_univ_eq_one,one_smul] using integral_prod_mul (μ:=(P:Measure (Vec p))) (ν:=Occupancy.gaussianColumn p) (fun x:Vec p=>‖x‖^k) (fun _:Vec p=>(1:ℝ))
  have e₂ : (∫z:Vec p×Vec p,‖z.2‖^k ∂μ)=∫x:Vec p,‖x‖^k ∂Occupancy.gaussianColumn p:=by
    simpa only [one_mul,integral_const,measureReal_univ_eq_one,one_smul] using integral_prod_mul (μ:=(P:Measure (Vec p))) (ν:=Occupancy.gaussianColumn p) (fun _:Vec p=>(1:ℝ)) (fun x:Vec p=>‖x‖^k)
  have bd(z:Vec p×Vec p):productEnvelope z^k≤(3:ℝ)^k*I z:=sumPower_bound _ _ (norm_nonneg _) (norm_nonneg _) k
  have inn:Integrable (fun z=>productEnvelope z^k) μ:=by
    apply (iI.const_mul ((3:ℝ)^k)).mono' ((product_envelope_meas p).pow_const _).aestronglyMeasurable
    filter_upwards with z;rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (zero_le_one.trans (product_envelope_one z)) _)];exact bd z
  refine ⟨inn,(integral_mono inn (iI.const_mul ((3:ℝ)^k)) bd).trans ?_⟩
  rw [integral_const_mul];apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a₁:=integral_add ((integrable_const (μ:=μ) (1:ℝ)).add i₁) i₂
  simp only [Pi.add_apply] at a₁
  change (∫z:Vec p×Vec p,1+‖z.1‖^k+‖z.2‖^k ∂μ)≤_
  rw [a₁,integral_add (integrable_const _) i₁,integral_const,measureReal_univ_eq_one,one_smul,e₁,e₂]
  change (∫ x:Vec p,‖x‖^k ∂Occupancy.gaussianColumn p) ≤ _ at d
  linarith only [b,d]

/-- One universal product-space envelope for native physical and comparison
rows. Its variance charge depends only on p; the sixth charge is linear in M. -/
theorem product_sixth_envelope (p:ℕ)[NeZero p]:∃ L K:ℝ,0<L ∧ 0<K ∧ ∀(P:RowLaw p){M:ℝ},
    0≤M → standardRows P → momentBound P 6 M →
    let μ:=(P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)
    (∀k:ℕ,k≤6→Integrable (fun z=>productEnvelope z^k) μ) ∧
    (∫z,productEnvelope z^2 ∂μ)≤L ∧ (∫z,productEnvelope z^6 ∂μ)≤K*(1+M):=by
  let L:=9*(1+(p:ℝ)+p*gaussianAbsolute 2)
  let K:=729*(1+(p:ℝ)+p*gaussianAbsolute 6)
  have G(i:ℕ):0≤gaussianAbsolute i:=integral_nonneg (fun _=>rpow_nonneg (abs_nonneg _) _)
  have g2:=G 2;have g6:=G 6
  refine ⟨L,K,by dsimp [L];positivity,by dsimp [K];positivity,?_⟩
  intro P M mp st mom μ
  have d₂:=product_power P 2 (variance_one_budget P st)
  have d₆:=product_power P 6 mom
  refine ⟨?_,by simpa only [L,mul_one,Nat.cast_ofNat,show (3:ℝ)^2=9 by norm_num] using d₂.2,?_⟩
  · intro k hk
    apply d₆.1.mono' ((product_envelope_meas p).pow_const _).aestronglyMeasurable
    filter_upwards with z;rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (zero_le_one.trans (product_envelope_one z)) _)]
    exact pow_le_pow_right₀ (product_envelope_one z) hk
  · apply d₆.2.trans
    dsimp only [K];norm_num
    have gn : 0≤gaussianAbsolute (6:ℝ):=by simpa using G 6
    nlinarith only [Nat.cast_nonneg (α:=ℝ) p,mp,mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) gn) mp]
end SelfNormalized.BootstrapInterpolation
#print axioms SelfNormalized.BootstrapInterpolation.product_sixth_envelope
