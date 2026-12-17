/-
  Half-sample crossing over the bootstrap weights for one column (GAP 5 fix, part 2).
  Under the column tilt `θ · Σ aᵢwᵢ` the weights stay independent (`tilt_pi`); the lifted
  statistic splits over a coordinate set `I`, and a width depending on one half is charged by
  the scalar concentration of the other half (`tilted_half_cross`).
-/
import SelfNormalized.Section814WeightHalf

open MeasureTheory Real Finset Complex

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n : ℕ}

theorem tilt_pi (ν : ProbabilityMeasure ℝ) (θ : ℝ) {B : ℝ} (weights : weightClass ν B) (a : Vec n) :
    (sample ν n).tilted (fun w => θ * linW a w) =
      Measure.pi fun i => (ν : Measure ℝ).tilted (fun y => (θ * a i) * y) := by
  have e : (fun w : Vec n => θ * linW a w) = fun w => ∑ i, (fun i y => (θ * a i) * y) i (w i) := by
    funext w; unfold linW; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e]
  exact pi_tilted (ν : Measure ℝ) (fun i y => (θ * a i) * y)
    (fun i => exp_tilt_integrable weights (θ * a i))

theorem linW_smul (θ : ℝ) (a : Vec n) :
    (fun w => linW (fun i => θ * a i) w) = fun w => θ * linW a w := by
  funext w; unfold linW; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring

/-- Restriction of a coefficient vector to a coordinate set. -/
def onI (I : Finset (Fin n)) (a : Vec n) : Vec n := fun i => if i ∈ I then a i else 0

theorem liftSum_splitI (I : Finset (Fin n)) (a r w : Vec n) :
    liftSum a r w = liftSum (onI I a) (onI I r) w + liftSum (onI Iᶜ a) (onI Iᶜ r) w := by
  unfold liftSum onI
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ I
  · have : i ∉ Iᶜ := by simp [h]
    simp [h, this]
  · have : i ∈ Iᶜ := by simp [h]
    simp [h, this]

theorem liftSum_onI_merge (I : Finset (Fin n)) (a r u v : Vec n) :
    liftSum (onI I a) (onI I r) (mergeI I u v) = liftSum (onI I a) (onI I r) u := by
  unfold liftSum onI mergeI
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ I <;> simp [h]

theorem liftSum_onIc_merge (I : Finset (Fin n)) (a r u v : Vec n) :
    liftSum (onI Iᶜ a) (onI Iᶜ r) (mergeI I u v) = liftSum (onI Iᶜ a) (onI Iᶜ r) v := by
  unfold liftSum onI mergeI
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ I <;> simp [h]

theorem mergeI_compl (I : Finset (Fin n)) (u v : Vec n) : mergeI Iᶜ u v = mergeI I v u := by
  funext i; unfold mergeI; by_cases h : i ∈ I <;> simp [h]

/-- Half-sum concentration under the full column tilt, all widths `δ ≥ 0`. -/
theorem tilted_half_conc (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (a e r : Vec n) (θ : ℝ) (J : Finset (Fin n)) {c u₁ T₀ Ξ : ℝ} (hc : 0 < c) (hu₁ : 0 < u₁)
    (hS : 0 < ∑ i, onI J e i ^ 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθ : ∀ i, |θ * a i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * e i ^ 2 ≤ u₁ ^ 2)
    (Is : Finset (Fin n)) (hI : (Is.card : ℝ) * u₁ ^ 2 ≤ Ξ ^ 2 * ∑ i, onI J e i ^ 2) (x δ : ℝ) (hδ : 0 ≤ δ) :
    haveI := isProbabilityMeasure_tilted (μ := sample ν n) (exp_linW_integrable ν weights θ a)
    ((sample ν n).tilted (fun w => θ * linW a w)).real
        {w | |liftSum (onI J e) (onI J r) w - x| ≤ δ} ≤
      Real.exp (1 / 2) / Real.sqrt (2 * (c * ∑ i, onI J e i ^ 2)) * δ +
        Real.exp (1 / 2) * Real.exp (-(c * u₁ ^ 2)) ^ Is.card := by
  haveI := isProbabilityMeasure_tilted (μ := sample ν n) (exp_linW_integrable ν weights θ a)
  have ha' : ∀ i, Ξ ^ 2 * onI J e i ^ 2 ≤ u₁ ^ 2 := fun i => by
    unfold onI; split_ifs
    · exact ha i
    · simp; positivity
  have hb : ∀ i, |(fun i => θ * a i) i| ≤ T₀ := hθ
  have conc : ∀ κ, 0 < κ →
      ((sample ν n).tilted (fun w => θ * linW a w)).real
        {w | |liftSum (onI J e) (onI J r) w - x| ≤ κ} ≤
      Real.exp (1 / 2) / Real.sqrt (2 * (c * ∑ i, onI J e i ^ 2)) * κ +
        Real.exp (1 / 2) * Real.exp (-(c * u₁ ^ 2)) ^ Is.card := fun κ hκ => by
    have h := tilted_lift_concentrationB ν weights (fun i => θ * a i) (onI J e) (onI J r) hc hu₁ hS
      hdampT hb ha' Is hI hκ x
    rw [linW_smul] at h
    refine h.trans (le_of_eq ?_)
    ring
  set K := Real.exp (1 / 2) / Real.sqrt (2 * (c * ∑ i, onI J e i ^ 2))
  have hK : 0 < K := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))
  rcases hδ.lt_or_eq with hδ' | hδ'
  · exact conc δ hδ'
  · subst hδ'
    rw [mul_zero, zero_add]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := conc (ε / K) (div_pos hε hK)
    have hsub : {w | |liftSum (onI J e) (onI J r) w - x| ≤ 0} ⊆
        {w | |liftSum (onI J e) (onI J r) w - x| ≤ ε / K} := fun w hw =>
      le_trans hw (div_pos hε hK).le
    have hKe : K * (ε / K) = ε := by field_simp
    rw [hKe] at h
    linarith [measureReal_mono (μ := (sample ν n).tilted (fun w => θ * linW a w)) hsub]

/-- **Tilted half-crossing.** A width depending on the coordinates in `I` only is charged by
the scalar concentration of the lifted half-sum over `Iᶜ`. -/
theorem tilted_half_cross (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (a e r : Vec n) (θ : ℝ) (I : Finset (Fin n)) {c u₁ T₀ Ξ : ℝ} (hc : 0 < c) (hu₁ : 0 < u₁)
    (hS : 0 < ∑ i, onI Iᶜ e i ^ 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθ : ∀ i, |θ * a i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * e i ^ 2 ≤ u₁ ^ 2)
    (Is : Finset (Fin n)) (hI : (Is.card : ℝ) * u₁ ^ 2 ≤ Ξ ^ 2 * ∑ i, onI Iᶜ e i ^ 2)
    (W : Vec n → ℝ) (mW : Measurable W) (hW : ∀ u v, W (mergeI I u v) = W u) (hW0 : ∀ w, 0 ≤ W w)
    (Wi : Integrable W ((sample ν n).tilted (fun w => θ * linW a w))) (s : ℝ) :
    ((sample ν n).tilted (fun w => θ * linW a w)).real {w | |liftSum e r w - s| ≤ W w} ≤
      Real.exp (1 / 2) / Real.sqrt (2 * (c * ∑ i, onI Iᶜ e i ^ 2)) *
          (∫ w, W w ∂(sample ν n).tilted (fun w => θ * linW a w)) +
        Real.exp (1 / 2) * Real.exp (-(c * u₁ ^ 2)) ^ Is.card := by
  have hpi := tilt_pi ν θ weights a
  haveI : ∀ i, IsProbabilityMeasure ((ν : Measure ℝ).tilted (fun y => (θ * a i) * y)) :=
    fun i => isProbabilityMeasure_tilted (exp_tilt_integrable weights (θ * a i))
  have hcond := fun x δ hδ => tilted_half_conc ν weights a e r θ Iᶜ hc hu₁ hS hdampT hθ ha Is hI x δ hδ
  simp only [hpi] at hcond Wi ⊢
  have hset : {w : Vec n | |liftSum e r w - s| ≤ W w} =
      {w | |liftSum (onI I e) (onI I r) w + liftSum (onI Iᶜ e) (onI Iᶜ r) w - s| ≤ W w} := by
    ext w; simp only [Set.mem_setOf_eq, ← liftSum_splitI]
  rw [hset]
  exact pi_half_crossing _ I _ _ W (liftSum_measurable _ _) (liftSum_measurable _ _) mW
    (liftSum_onI_merge I e r) (liftSum_onIc_merge I e r) hW hW0 Wi
    (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))).le
    (by positivity) hcond s

/-- Linearization of a column crossing with an additive lifted shift `g`:
`|L/√(1+Q) + g − s| ≤ U ⇒ |L + g − sQ/2 − s| ≤ sQ²/2 + |g||Q| + 2U`. -/
theorem lin_of_cross {L Q g s U : ℝ} (hQ : |Q| ≤ 1 / 2) (hs : 0 ≤ s) (hU : 0 ≤ U)
    (h : |L / Real.sqrt (1 + Q) + g - s| ≤ U) :
    |L + g - s * Q / 2 - s| ≤ s * Q ^ 2 / 2 + |g| * |Q| + 2 * U := by
  have hQ' := abs_le.mp hQ
  have h1Q : 0 < 1 + Q := by linarith
  set r := Real.sqrt (1 + Q) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr h1Q
  have hr2 : r ^ 2 = 1 + Q := Real.sq_sqrt h1Q.le
  have hup : r ≤ 1 + Q / 2 := by
    have h2 : (1 + Q) ≤ (1 + Q / 2) ^ 2 := by nlinarith [sq_nonneg Q]
    calc r = Real.sqrt (1 + Q) := hr
      _ ≤ Real.sqrt ((1 + Q / 2) ^ 2) := Real.sqrt_le_sqrt h2
      _ = 1 + Q / 2 := Real.sqrt_sq (by linarith)
  have hlo : 1 + Q / 2 - Q ^ 2 / 2 ≤ r := by
    have hu : 0 < 1 + Q / 2 - Q ^ 2 / 2 := by nlinarith
    have hsq : (1 + Q / 2 - Q ^ 2 / 2) ^ 2 ≤ r ^ 2 := by
      rw [hr2]
      have : Q ^ 2 * (-(3 / 4) - Q / 2 + Q ^ 2 / 4) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg Q) (by nlinarith)
      nlinarith
    nlinarith [sq_nonneg (r - (1 + Q / 2 - Q ^ 2 / 2))]
  have hr2' : r ≤ 2 := by nlinarith
  have hQ2 : Q ^ 2 ≤ |Q| / 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg Q]
  have hr1 : |r - 1| ≤ |Q| := by
    rw [abs_le]; constructor
    · have := neg_abs_le Q; nlinarith
    · have := le_abs_self Q; nlinarith
  have hgr : |g * (r - 1)| ≤ |g| * |Q| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hr1 (abs_nonneg g)
  have hgr' := abs_le.mp hgr
  have hb := abs_le.mp h
  have eL : L = (L / r) * r := by field_simp
  have u1 : L / r ≤ s - g + U := by linarith [hb.2]
  have u2 : s - g - U ≤ L / r := by linarith [hb.1]
  have hU' : L ≤ (s - g + U) * r := by rw [eL]; exact mul_le_mul_of_nonneg_right u1 hr0.le
  have hLo : (s - g - U) * r ≤ L := by rw [eL]; exact mul_le_mul_of_nonneg_right u2 hr0.le
  have a1 : s * r ≤ s * (1 + Q / 2) := mul_le_mul_of_nonneg_left hup hs
  have a2 : s * (1 + Q / 2 - Q ^ 2 / 2) ≤ s * r := mul_le_mul_of_nonneg_left hlo hs
  have a3 : U * r ≤ U * 2 := mul_le_mul_of_nonneg_left hr2' hU
  have a4 : 0 ≤ U * r := mul_nonneg hU hr0.le
  have eg : g * r = g + g * (r - 1) := by ring
  rw [abs_le]; constructor <;> nlinarith

/-- Tail part (`η < |Q| ≤ 1/2`) of a column crossing, relative to the tilt. -/
theorem cross_tail (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (a α β : Vec n)
    (U : Vec n → ℝ) (mU : Measurable U)
    {θ lam s η ω₀ : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam) (hs : 0 ≤ s) (hω : 0 ≤ ω₀) :
    (sample ν n).real {w | |liftSum a (fun i => -s * a i ^ 2 / 2) w + liftSum α β w - s| ≤
        s * quadQ a w ^ 2 / 2 + |liftSum α β w| * |quadQ a w| + 2 * U w ∧ η < |quadQ a w| ∧
        |quadQ a w| ≤ 1 / 2 ∧ U w ≤ ω₀ ∧ |liftSum α β w| ≤ ω₀} ≤
      Real.exp (-(θ * (s - 3 * ω₀)) - lam * η) *
        ((∫ w, Real.exp (θ * linW a w + (θ * (s + ω₀) + lam) * quadQ a w) ∂sample ν n) +
          ∫ w, Real.exp (θ * linW a w + (-(θ * (s + ω₀) + lam)) * quadQ a w) ∂sample ν n) := by
  set r : Vec n := fun i => -s * a i ^ 2 / 2
  set E := {w | |liftSum a r w + liftSum α β w - s| ≤
        s * quadQ a w ^ 2 / 2 + |liftSum α β w| * |quadQ a w| + 2 * U w ∧ η < |quadQ a w| ∧
        |quadQ a w| ≤ 1 / 2 ∧ U w ≤ ω₀ ∧ |liftSum α β w| ≤ ω₀}
  have hEm : MeasurableSet E := by
    have mX := liftSum_measurable a r
    have mg := liftSum_measurable α β
    have mQ := quadQ_measurable a
    have m1 : Measurable fun w => |liftSum a r w + liftSum α β w - s| :=
      ((mX.add mg).sub measurable_const).abs
    have m2 : Measurable fun w =>
        s * quadQ a w ^ 2 / 2 + |liftSum α β w| * |quadQ a w| + 2 * U w :=
      ((((mQ.pow_const 2).const_mul s).div_const 2).add (mg.abs.mul mQ.abs)).add (mU.const_mul 2)
    exact (measurableSet_le m1 m2).inter
      ((measurableSet_lt measurable_const mQ.abs).inter
        ((measurableSet_le mQ.abs measurable_const).inter
          ((measurableSet_le mU measurable_const).inter (measurableSet_le mg.abs measurable_const))))
  set μ := θ * (s + ω₀) + lam
  set G : Vec n → ℝ := fun w => Real.exp (-(θ * (s - 3 * ω₀)) - lam * η) *
    (Real.exp (θ * linW a w + μ * quadQ a w) + Real.exp (θ * linW a w + (-μ) * quadQ a w))
  have iG : Integrable G (sample ν n) :=
    ((quad_mgf_integrable ν weights θ μ a).add (quad_mgf_integrable ν weights θ (-μ) a)).const_mul _
  have hG0 : ∀ w, 0 ≤ G w := fun w => by positivity
  have hpt : ∀ w, E.indicator (fun _ => (1 : ℝ)) w ≤ G w := fun w => by
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hw
      have hL : linW a w = liftSum a r w + s / 2 * quadQ a w := linW_eq_lift a s w
      have a1 := (abs_le.mp h1).1
      have hq2 : quadQ a w ^ 2 ≤ |quadQ a w| := by
        rw [← sq_abs]; nlinarith [abs_nonneg (quadQ a w)]
      have hqa : -|quadQ a w| ≤ quadQ a w := neg_abs_le _
      have hg := le_abs_self (liftSum α β w)
      have hgq : |liftSum α β w| * |quadQ a w| ≤ ω₀ * |quadQ a w| :=
        mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
      have lowL : s - s * |quadQ a w| - ω₀ * |quadQ a w| - 3 * ω₀ ≤ linW a w := by
        rw [hL]
        have b1 := mul_le_mul_of_nonneg_left hq2 hs
        have b2 := mul_le_mul_of_nonneg_left hqa hs
        linarith
      have key : 0 ≤ -(θ * (s - 3 * ω₀)) - lam * η + (θ * linW a w + μ * |quadQ a w|) := by
        simp only [μ]
        have := mul_le_mul_of_nonneg_left lowL hθ
        have := mul_le_mul_of_nonneg_left h2.le hlam
        nlinarith
      have habs : Real.exp (θ * linW a w + μ * |quadQ a w|) ≤
          Real.exp (θ * linW a w + μ * quadQ a w) + Real.exp (θ * linW a w + (-μ) * quadQ a w) := by
        rcases abs_cases (quadQ a w) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; linarith [Real.exp_pos (θ * linW a w + (-μ) * quadQ a w)]
        · rw [h, show μ * -quadQ a w = (-μ) * quadQ a w by ring]
          linarith [Real.exp_pos (θ * linW a w + μ * quadQ a w)]
      calc (1 : ℝ) ≤ Real.exp (-(θ * (s - 3 * ω₀)) - lam * η +
            (θ * linW a w + μ * |quadQ a w|)) := Real.one_le_exp key
        _ = Real.exp (-(θ * (s - 3 * ω₀)) - lam * η) *
            Real.exp (θ * linW a w + μ * |quadQ a w|) := Real.exp_add _ _
        _ ≤ G w := mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
    · rw [Set.indicator_of_not_mem hw]; exact hG0 w
  have hind : (sample ν n).real E = ∫ w, E.indicator (fun _ => (1 : ℝ)) w ∂sample ν n := by
    rw [show (fun _ : Vec n => (1 : ℝ)) = 1 from rfl, integral_indicator_one hEm]
  rw [hind]
  refine (integral_mono ((integrable_const (1 : ℝ)).indicator hEm) iG hpt).trans (le_of_eq ?_)
  simp only [G]
  rw [integral_const_mul, integral_add (quad_mgf_integrable ν weights θ μ a)
    (quad_mgf_integrable ν weights θ (-μ) a)]

/-- Far tail `|Q| > 1/2` (untilted). -/
theorem quad_far_tail_half (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (a : Vec n)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (sample ν n).real {w | 1 / 2 < |quadQ a w|} ≤ Real.exp (-(lam / 2)) *
      ((∫ w, Real.exp (0 * linW a w + lam * quadQ a w) ∂sample ν n) +
        ∫ w, Real.exp (0 * linW a w + (-lam) * quadQ a w) ∂sample ν n) := by
  set E := {w : Vec n | 1 / 2 < |quadQ a w|}
  have hEm : MeasurableSet E := measurableSet_lt measurable_const (quadQ_measurable a).abs
  set G : Vec n → ℝ := fun w => Real.exp (-(lam / 2)) *
    (Real.exp (0 * linW a w + lam * quadQ a w) + Real.exp (0 * linW a w + (-lam) * quadQ a w))
  have iG : Integrable G (sample ν n) :=
    ((quad_mgf_integrable ν weights 0 lam a).add
      (quad_mgf_integrable ν weights 0 (-lam) a)).const_mul _
  have hpt : ∀ w, E.indicator (fun _ => (1 : ℝ)) w ≤ G w := fun w => by
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      have hw' : 1 / 2 < |quadQ a w| := hw
      have habs : Real.exp (lam * |quadQ a w|) ≤
          Real.exp (0 * linW a w + lam * quadQ a w) +
            Real.exp (0 * linW a w + (-lam) * quadQ a w) := by
        simp only [zero_mul, zero_add]
        rcases abs_cases (quadQ a w) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; linarith [Real.exp_pos ((-lam) * quadQ a w)]
        · rw [h, show lam * -quadQ a w = (-lam) * quadQ a w by ring]
          linarith [Real.exp_pos (lam * quadQ a w)]
      have key : 0 ≤ -(lam / 2) + lam * |quadQ a w| := by nlinarith
      calc (1 : ℝ) ≤ Real.exp (-(lam / 2) + lam * |quadQ a w|) := Real.one_le_exp key
        _ = Real.exp (-(lam / 2)) * Real.exp (lam * |quadQ a w|) := Real.exp_add _ _
        _ ≤ G w := mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
    · rw [Set.indicator_of_not_mem hw]; simp only [G]; positivity
  have hind : (sample ν n).real E = ∫ w, E.indicator (fun _ => (1 : ℝ)) w ∂sample ν n := by
    rw [show (fun _ : Vec n => (1 : ℝ)) = 1 from rfl, integral_indicator_one hEm]
  rw [hind]
  refine (integral_mono ((integrable_const (1 : ℝ)).indicator hEm) iG hpt).trans (le_of_eq ?_)
  simp only [G]
  rw [integral_const_mul, integral_add (quad_mgf_integrable ν weights 0 lam a)
    (quad_mgf_integrable ν weights 0 (-lam) a)]


theorem liftSum_add' (a r α β w : Vec n) :
    liftSum a r w + liftSum α β w = liftSum (fun i => a i + α i) (fun i => r i + β i) w := by
  unfold liftSum; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring

/-- **Relative crossing bound for one column with a two-half width.** The column statistic
`L/√(1+Q)` (with `L = Σ aᵢwᵢ`, `Q = Σ aᵢ²(wᵢ²−1)`) plus a lifted shift `g = Σ(αᵢwᵢ + βᵢ(wᵢ²−1))`
lies within `U` of `s`, on the gate `U ≤ ω₀`, `|g| ≤ ω₀`. The linearized width
`sQ²/2 + (g² + Q²)/2 + 2U` is majorized by `W₁ + W₂`, `W₁` depending on the weights in `I` and
`W₂` on the others. The main term is `Z_θ e^{-θℓ}` times the tilted means of the half-widths plus
the scalar floors; the rest is the relative tail of `Q`. -/
theorem colCross_le (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (a α β : Vec n) (θ : ℝ) (hθ0 : 0 ≤ θ) (I : Finset (Fin n))
    {c u₁ T₀ Ξ s η ω₀ lam lam' : ℝ} (hc : 0 < c) (hu₁ : 0 < u₁) (hs : 0 < s) (hη : 0 < η)
    (hω : 0 ≤ ω₀) (hlam : 0 ≤ lam) (hlam' : 0 ≤ lam')
    (hS₁ : 0 < ∑ i, onI I (fun i => a i + α i) i ^ 2)
    (hS₂ : 0 < ∑ i, onI Iᶜ (fun i => a i + α i) i ^ 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθa : ∀ i, |θ * a i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * (a i + α i) ^ 2 ≤ u₁ ^ 2)
    (Is₁ Is₂ : Finset (Fin n))
    (hI₁ : (Is₁.card : ℝ) * u₁ ^ 2 ≤ Ξ ^ 2 * ∑ i, onI I (fun i => a i + α i) i ^ 2)
    (hI₂ : (Is₂.card : ℝ) * u₁ ^ 2 ≤ Ξ ^ 2 * ∑ i, onI Iᶜ (fun i => a i + α i) i ^ 2)
    (U W₁ W₂ : Vec n → ℝ) (mU : Measurable U) (m₁ : Measurable W₁) (m₂ : Measurable W₂)
    (hW₁ : ∀ u v, W₁ (mergeI I u v) = W₁ u) (hW₂ : ∀ u v, W₂ (mergeI I u v) = W₂ v)
    (hU0 : ∀ w, 0 ≤ U w) (h0₁ : ∀ w, 0 ≤ W₁ w) (h0₂ : ∀ w, 0 ≤ W₂ w)
    (hmaj : ∀ w, s * quadQ a w ^ 2 / 2 + (liftSum α β w ^ 2 + quadQ a w ^ 2) / 2 + 2 * U w ≤
      W₁ w + W₂ w)
    (i₁ : Integrable W₁ ((sample ν n).tilted (fun w => θ * linW a w)))
    (i₂ : Integrable W₂ ((sample ν n).tilted (fun w => θ * linW a w))) :
    (sample ν n).real {w | |linW a w / Real.sqrt (1 + quadQ a w) + liftSum α β w - s| ≤ U w ∧
        U w ≤ ω₀ ∧ |liftSum α β w| ≤ ω₀} ≤
      (∏ i, tiltNorm ν (θ * a i)) *
          Real.exp (-(θ * (s - s * η / 2 - s * η ^ 2 / 2 - η * ω₀ - 3 * ω₀))) *
        ((Real.exp (1 / 2) / Real.sqrt (2 * (c * ∑ i, onI Iᶜ (fun i => a i + α i) i ^ 2)) *
              (∫ w, 2 * W₁ w ∂(sample ν n).tilted (fun w => θ * linW a w)) +
            Real.exp (1 / 2) * Real.exp (-(c * u₁ ^ 2)) ^ Is₂.card) +
          (Real.exp (1 / 2) / Real.sqrt (2 * (c * ∑ i, onI I (fun i => a i + α i) i ^ 2)) *
              (∫ w, 2 * W₂ w ∂(sample ν n).tilted (fun w => θ * linW a w)) +
            Real.exp (1 / 2) * Real.exp (-(c * u₁ ^ 2)) ^ Is₁.card)) +
      Real.exp (-(θ * (s - 3 * ω₀)) - lam * η) *
        ((∫ w, Real.exp (θ * linW a w + (θ * (s + ω₀) + lam) * quadQ a w) ∂sample ν n) +
          ∫ w, Real.exp (θ * linW a w + (-(θ * (s + ω₀) + lam)) * quadQ a w) ∂sample ν n) +
      Real.exp (-(lam' / 2)) *
        ((∫ w, Real.exp (0 * linW a w + lam' * quadQ a w) ∂sample ν n) +
          ∫ w, Real.exp (0 * linW a w + (-lam') * quadQ a w) ∂sample ν n) := by
  haveI := isProbabilityMeasure_tilted (μ := sample ν n) (exp_linW_integrable ν weights θ a)
  set μθ := (sample ν n).tilted (fun w => θ * linW a w) with hμθ
  set r : Vec n := fun i => -s * a i ^ 2 / 2 with hr
  set e : Vec n := fun i => a i + α i with he
  set r' : Vec n := fun i => r i + β i with hr'
  have hY : ∀ w, liftSum e r' w = liftSum a r w + liftSum α β w := fun w => (liftSum_add' a r α β w).symm
  have mY := liftSum_measurable e r'
  have mg := liftSum_measurable α β
  have mQ := quadQ_measurable a
  set A := {w | |liftSum e r' w - s| ≤ s * quadQ a w ^ 2 / 2 + |liftSum α β w| * |quadQ a w| + 2 * U w ∧
    |quadQ a w| ≤ η ∧ U w ≤ ω₀ ∧ |liftSum α β w| ≤ ω₀}
  set Bt := {w | |liftSum a (fun i => -s * a i ^ 2 / 2) w + liftSum α β w - s| ≤
        s * quadQ a w ^ 2 / 2 + |liftSum α β w| * |quadQ a w| + 2 * U w ∧ η < |quadQ a w| ∧
        |quadQ a w| ≤ 1 / 2 ∧ U w ≤ ω₀ ∧ |liftSum α β w| ≤ ω₀}
  set Cf := {w : Vec n | 1 / 2 < |quadQ a w|}
  have hsub : {w | |linW a w / Real.sqrt (1 + quadQ a w) + liftSum α β w - s| ≤ U w ∧
      U w ≤ ω₀ ∧ |liftSum α β w| ≤ ω₀} ⊆ (A ∪ Bt) ∪ Cf := by
    intro w ⟨hw1, hw2, hw3⟩
    by_cases hC : 1 / 2 < |quadQ a w|
    · exact Or.inr hC
    · push_neg at hC
      have hl := lin_of_cross hC hs.le (hU0 w) hw1
      have hL : linW a w = liftSum a r w + s / 2 * quadQ a w := linW_eq_lift a s w
      have e1 : linW a w + liftSum α β w - s * quadQ a w / 2 - s =
          liftSum a r w + liftSum α β w - s := by rw [hL]; ring
      rw [e1] at hl
      by_cases hB : η < |quadQ a w|
      · exact Or.inl (Or.inr ⟨hl, hB, hC, hw2, hw3⟩)
      · push_neg at hB
        refine Or.inl (Or.inl ⟨?_, hB, hw2, hw3⟩)
        rw [hY]
        exact hl
  -- main part
  have hAm : MeasurableSet A := by
    have m1 : Measurable fun w => |liftSum e r' w - s| := (mY.sub measurable_const).abs
    exact (measurableSet_le m1 (((((mQ.pow_const 2).const_mul s).div_const 2).add
      (mg.abs.mul mQ.abs)).add (mU.const_mul 2))).inter
      ((measurableSet_le mQ.abs measurable_const).inter
        ((measurableSet_le mU measurable_const).inter (measurableSet_le mg.abs measurable_const)))
  have hLA : ∀ w ∈ A, s - s * η / 2 - s * η ^ 2 / 2 - η * ω₀ - 3 * ω₀ ≤ linW a w := fun w hw => by
    obtain ⟨h1, h2, h3, h4⟩ := hw
    have hL : linW a w = liftSum a r w + s / 2 * quadQ a w := linW_eq_lift a s w
    rw [hL]
    rw [hY] at h1
    have a1 := (abs_le.mp h1).1
    have a2 := (abs_le.mp h2).1
    have hgq : |liftSum α β w| * |quadQ a w| ≤ ω₀ * η :=
      mul_le_mul h4 h2 (abs_nonneg _) hω
    have hg := le_abs_self (liftSum α β w)
    have : s / 2 * (-η) ≤ s / 2 * quadQ a w := mul_le_mul_of_nonneg_left a2 (by linarith)
    have hq2 : quadQ a w ^ 2 ≤ η ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have := mul_le_mul_of_nonneg_left hq2 hs.le
    linarith
  have hu := untilt_le ν weights θ a hθ0 A hAm hLA
  rw [← hμθ] at hu
  have hA3 : A ⊆ {w | |liftSum e r' w - s| ≤ 2 * W₁ w} ∪ {w | |liftSum e r' w - s| ≤ 2 * W₂ w} := by
    intro w ⟨h1, _, _⟩
    have hm := hmaj w
    have hgq : |liftSum α β w| * |quadQ a w| ≤ (liftSum α β w ^ 2 + quadQ a w ^ 2) / 2 := by
      have := sq_nonneg (|liftSum α β w| - |quadQ a w|)
      rw [sub_sq, sq_abs, sq_abs] at this
      linarith
    rcases le_or_lt (|liftSum e r' w - s|) (2 * W₁ w) with n2 | n2
    · exact Or.inl n2
    rcases le_or_lt (|liftSum e r' w - s|) (2 * W₂ w) with n3 | n3
    · exact Or.inr n3
    exfalso; linarith
  have c2 := tilted_half_cross ν weights a e r' θ I hc hu₁ hS₂ hdampT hθa ha Is₂ hI₂
    (fun w => 2 * W₁ w) (m₁.const_mul 2) (fun u v => by simp only [hW₁])
    (fun w => by have := h0₁ w; positivity) (i₁.const_mul 2) s
  have hS₁' : 0 < ∑ i, onI Iᶜᶜ e i ^ 2 := by rwa [compl_compl]
  have hI₁' : (Is₁.card : ℝ) * u₁ ^ 2 ≤ Ξ ^ 2 * ∑ i, onI Iᶜᶜ e i ^ 2 := by rwa [compl_compl]
  have c3 := tilted_half_cross ν weights a e r' θ Iᶜ hc hu₁ hS₁' hdampT hθa ha Is₁ hI₁'
    (fun w => 2 * W₂ w) (m₂.const_mul 2)
    (fun u v => by simp only [mergeI_compl, hW₂])
    (fun w => by have := h0₂ w; positivity) (i₂.const_mul 2) s
  rw [compl_compl] at c3
  rw [← hμθ] at c2 c3
  have hμA : μθ.real A ≤ _ := (measureReal_mono hA3).trans (measureReal_union_le _ _)
  have hmain := hu.trans (mul_le_mul_of_nonneg_left (hμA.trans (add_le_add c2 c3))
      (mul_nonneg (tiltNorm_prod_pos ν weights θ a).le (Real.exp_pos _).le))
  have tl := cross_tail ν weights a α β U mU (θ := θ) (lam := lam) (s := s) (η := η) (ω₀ := ω₀)
    hθ0 hlam hs.le hω
  have fr := quad_far_tail_half ν weights a hlam'
  calc _ ≤ (sample ν n).real ((A ∪ Bt) ∪ Cf) := measureReal_mono hsub
    _ ≤ (sample ν n).real (A ∪ Bt) + (sample ν n).real Cf := measureReal_union_le _ _
    _ ≤ ((sample ν n).real A + (sample ν n).real Bt) + (sample ν n).real Cf :=
        add_le_add_right (measureReal_union_le _ _) _
    _ ≤ _ := add_le_add (add_le_add hmain tl) fr

end Section811
end OrdinaryWildThreeHalves
