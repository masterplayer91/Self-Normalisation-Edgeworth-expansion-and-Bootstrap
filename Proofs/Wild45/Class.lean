import Wild45.Moments
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}


open PowerSumDensity

theorem reflected (c : ℝ) :
    (gaussianReal c 1).map (fun z => -z) = gaussianReal (-c) 1 := by
  simpa using (gaussianReal_map_const_mul (μ:=c) (v:=1) (-1))

theorem symmetric {Q : RowLaw 1} (h : Q ∈ Family q) :
    (scalar Q).map (fun z => -z) = scalar Q := by
  obtain ⟨A,r,r1,_,r0,_,_,rfl⟩ := h
  unfold scalar
  rw [projection A r r0 r1]
  have m : Measurable (fun z : ℝ => -z) := by fun_prop
  rw [Measure.map_add _ _ m, Measure.map_add _ _ m, Measure.map_smul,
      Measure.map_smul, Measure.map_smul, reflected, reflected, reflected]
  simp only [neg_zero,neg_neg]
  rw [add_assoc,add_assoc,add_comm (ENNReal.ofReal (r/2) • gaussianReal A 1)]

theorem base_gap (k : ℕ) (kp : 0 < k) :
    ∃ b : ℝ, 0 < b ∧ ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 → ∀ t : V k, b^2 ≤ ∑ i, (t i)^2 →
       ‖phi N01 (fun z => phase t (z/σ))‖ ≤ 1/2 := by
  obtain ⟨B,Bp,h⟩ := far k kp
  refine ⟨B*2^k,by positivity,?_⟩
  intro σ s1 s2 t tl
  have sp : 0 < σ := by linarith
  let w : V k := fun i => t i / σ^(i.val+1)
  have idp : (fun z => phase t (z/σ)) = phase w := by
    funext z
    unfold phase w
    apply sum_congr rfl
    intro i _
    rw [div_pow]
    ring
  rw [idp]
  apply h
  have u : ∑ i, (t i)^2 ≤ (∑ i, (w i)^2) * (2^k)^2 := by
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    have pl : σ^(i.val+1) ≤ (2:ℝ)^k :=
      (pow_le_pow_left₀ sp.le s2 _).trans (pow_le_pow_right₀ (by norm_num) i.isLt)
    have te : t i = w i * σ^(i.val+1) := (div_mul_cancel₀ _ (by positivity)).symm
    conv_lhs => rw [te,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) pl 2) (sq_nonneg _)
  rw [mul_pow] at tl
  exact le_of_mul_le_mul_right (tl.trans u) (by positivity)

theorem mixture_gap (r0 : 0 ≤ r) (r1 : r ≤ 1) (rh : r ≤ 1/2) (A : ℝ)
    (f : ℝ → ℝ) (fm : Measurable f) (hf : ‖phi N01 f‖ ≤ 1/2) :
    ‖phi (scalar (P A r r1)) f‖ ≤ 3/4 := by
  let g := fun z => Complex.exp ((f z : ℂ)*Complex.I)
  have gm : Measurable g := by unfold g; fun_prop
  have gn (z : ℝ) : ‖g z‖ = 1 := by simp [g,Complex.norm_exp]
  have gi (c : ℝ) : Integrable (fun z => g (z+c)) N01 := by
    exact Integrable.mono' (integrable_const (1:ℝ))
      (gm.comp (by fun_prop : Measurable (fun z : ℝ => z+c))).aestronglyMeasurable
      (ae_of_all _ fun z => (gn _).le)
  have ub (c : ℝ) : ‖∫ z, g (z+c) ∂N01‖ ≤ 1 := by
    apply (norm_integral_le_integral_norm _).trans
    simp [gn]
  change ‖∫ z, g z ∂scalar (P A r r1)‖ ≤ _
  rw [(mix A r0 r1 g gm gi).2]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr r1),
    abs_of_nonneg (show 0 ≤ r/2 by positivity)]
  change ‖∫ z, g z ∂N01‖ ≤ 1/2 at hf
  linarith [mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr r1),
    mul_le_mul_of_nonneg_left (ub A) (show 0 ≤ r/2 by positivity),
    mul_le_mul_of_nonneg_left (ub (-A)) (show 0 ≤ r/2 by positivity)]

def UniformGap (q : ℝ) (k : ℕ) (b : ℝ) : Prop :=
  ∀ Q ∈ Family q, ∀ t : V k, b^2 ≤ ∑ i, (t i)^2 →
    ‖phi (scalar Q) (fun z => phase t (z/sd Q))‖ ≤ 3/4

theorem gap (hq : 2 ≤ q) (k : ℕ) (kp : 0 < k) :
    ∃ b : ℝ, 0 < b ∧ UniformGap q k b := by
  obtain ⟨B,Bp,h⟩ := base_gap k kp
  refine ⟨B,Bp,?_⟩
  intro Q hQ t ht
  have ⟨l,u⟩ := sd_range hq hQ
  obtain ⟨A,r,r1,_,r0,rh,_,rfl⟩ := hQ
  exact mixture_gap r0 r1 rh A _ (by unfold phase; fun_prop) (h _ l u t ht)

theorem gaps (hq : 2 ≤ q) :
    ∃ b : ℝ, 0 < b ∧ UniformGap q 2 b ∧ UniformGap q 3 b ∧ UniformGap q 4 b := by
  obtain ⟨u,up,hu⟩ := gap hq 2 (by decide)
  obtain ⟨v,vp,hv⟩ := gap hq 3 (by decide)
  obtain ⟨w,wp,hw⟩ := gap hq 4 (by decide)
  refine ⟨u+v+w,by positivity,?_,?_,?_⟩
  · exact fun Q hQ t ht => hu Q hQ t ((pow_le_pow_left₀ up.le (by linarith) 2).trans ht)
  · exact fun Q hQ t ht => hv Q hQ t ((pow_le_pow_left₀ vp.le (by linarith) 2).trans ht)
  · exact fun Q hQ t ht => hw Q hQ t ((pow_le_pow_left₀ wp.le (by linarith) 2).trans ht)

end Wild45
#print axioms Wild45.symmetric
#print axioms Wild45.gaps
