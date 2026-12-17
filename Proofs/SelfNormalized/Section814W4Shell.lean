/-
  (W4) route, step 5: shells. On the strip of a column, split the rows in two halves `I`, `Iᶜ`
  and let `R = max(|Q_I|, |Q_{Iᶜ}|)`. On a dyadic shell `R ∈ (q, 2q]` the window is `8 s q²` and the
  untilting cost `e^{4s²q}` is paid by the weighted Markov factor `Q_H² e^{4s²(|Q_H| - q)}/q²` on the
  half `H` where `|Q_H| > q`, while the other half carries the concentration.
-/
import SelfNormalized.Section814W4Split

open MeasureTheory Real Finset Complex

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n : ℕ}

theorem split_F_integrable (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (θ : ℝ) (a b : Vec n) {κ : ℝ} (hκ : 0 ≤ κ) :
    Integrable (fun w => Real.exp (θ * linW a w) *
      (quadQ b w ^ 2 * Real.exp (κ * |quadQ b w|))) (sample ν n) := by
  have i1 := fun μ => splitTilt_integrable ν weights θ μ a b
  have iS : Integrable (fun w => 4 / 1 ^ 2 * (Real.exp (-(1 * 0)) *
      (Real.exp (splitTilt θ (1 + κ) a b w) + Real.exp (splitTilt θ (1 - κ) a b w)) +
      Real.exp (1 * 0) * (Real.exp (splitTilt θ (-1 + κ) a b w) +
        Real.exp (splitTilt θ (-1 - κ) a b w))) +
      2 * 0 ^ 2 * (Real.exp (splitTilt θ κ a b w) + Real.exp (splitTilt θ (-κ) a b w)))
      (sample ν n) :=
    ((((i1 _).add (i1 _)).const_mul _).add (((i1 _).add (i1 _)).const_mul _)).const_mul _ |>.add
      (((i1 _).add (i1 _)).const_mul _)
  refine iS.mono' ?_ (ae_of_all _ fun w => ?_)
  · have := quadQ_measurable b; have := linW_measurable a
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h := sq_exp_abs_le (quadQ b w) 0 1 κ one_pos hκ
    have hL := Real.exp_pos (θ * linW a w)
    refine (mul_le_mul_of_nonneg_left h hL.le).trans (le_of_eq ?_)
    simp only [splitTilt, Real.exp_add]
    ring

/-- **One shell, one half.** -/
theorem shell_le (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (a b : Vec n) (J : Finset (Fin n)) (hJ : ∀ i ∈ J, b i = 0) {s q ε c u₁ T₀ Ξ : ℝ}
    (hs : 0 < s) (hq : 0 < q) (hε : 0 < ε) (hc : 0 < c) (hu₁ : 0 < u₁)
    (hSJ : 0 < ∑ i ∈ J, a i ^ 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθ : ∀ i, |s * a i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * a i ^ 2 ≤ u₁ ^ 2)
    (Is : Finset (Fin n)) (hIs : Is ⊆ J) (hI : ∀ i ∈ Is, u₁ ≤ Ξ * |a i|)
    (hrow : ∀ i, (ε + 4 * s ^ 2) * b i ^ 2 * (B ^ 2 + 1) ≤ 1) :
    (sample ν n).real {w | |liftSum a (fun i => -s * a i ^ 2 / 2) w - s| ≤ 8 * s * q ^ 2 ∧
        s - 4 * s * q ≤ linW a w ∧ q < |quadQ b w|} ≤
      Real.exp (-s ^ 2) / q ^ 2 *
        ((Real.exp (1 / 2) * (8 * s * q ^ 2 / Real.sqrt (2 * (c * ∑ i ∈ J, a i ^ 2)) +
          Real.exp (-(c * u₁ ^ 2)) ^ Is.card)) *
        ((∏ i, tiltNorm ν (s * a i)) *
          (Real.exp (4 * s ^ 2 * quadMean2 ν s a b) +
            Real.exp (-(4 * s ^ 2 * quadMean2 ν s a b))) *
          (8 / ε ^ 2 * Real.exp ((ε + 4 * s ^ 2) ^ 2 * ((B ^ 2 + 1) ^ 2 * ∑ i, b i ^ 4)) +
            2 * quadMean2 ν s a b ^ 2 *
              Real.exp ((4 * s ^ 2) ^ 2 * ((B ^ 2 + 1) ^ 2 * ∑ i, b i ^ 4))))) := by
  set r : Vec n := fun i => -s * a i ^ 2 / 2
  set κ := 4 * s ^ 2 with hκdef
  have hκ : 0 ≤ κ := by positivity
  set A : Set (Vec n) := {w | |liftSum a r w - s| ≤ 8 * s * q ^ 2}
  have hX := liftSum_measurable a r
  have hLm := linW_measurable a
  have hQm := quadQ_measurable b
  have hA : MeasurableSet A := measurableSet_le (hX.sub_const s).abs measurable_const
  set E : Set (Vec n) := {w | |liftSum a r w - s| ≤ 8 * s * q ^ 2 ∧
    s - 4 * s * q ≤ linW a w ∧ q < |quadQ b w|}
  have hEm : MeasurableSet E := by
    exact (measurableSet_le (hX.sub_const s).abs measurable_const).inter
      ((measurableSet_le measurable_const hLm).inter
        (measurableSet_lt measurable_const hQm.abs))
  set F : Vec n → ℝ := fun w => Real.exp (s * linW a w) *
    (quadQ b w ^ 2 * Real.exp (κ * |quadQ b w|))
  set K := Real.exp (-s ^ 2) / q ^ 2
  have hK : 0 ≤ K := by positivity
  set Cc := Real.exp (1 / 2) * (8 * s * q ^ 2 / Real.sqrt (2 * (c * ∑ i ∈ J, a i ^ 2)) +
    Real.exp (-(c * u₁ ^ 2)) ^ Is.card)
  have hCc : 0 ≤ Cc := by positivity
  have iF := split_F_integrable ν weights s a b hκ
  have iAF : Integrable (A.indicator F) (sample ν n) := iF.indicator hA
  have hpt : ∀ w, E.indicator (fun _ => (1 : ℝ)) w ≤ K * A.indicator F w := fun w => by
    by_cases hw : w ∈ E
    · have hwA : w ∈ A := hw.1
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hwA]
      obtain ⟨_, hl, hQ⟩ := hw
      have hQ2 : q ^ 2 ≤ quadQ b w ^ 2 := by
        rw [← sq_abs (quadQ b w)]; exact pow_le_pow_left₀ hq.le hQ.le 2
      have e1 : Real.exp (s * (s - 4 * s * q)) ≤ Real.exp (s * linW a w) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hs.le)
      have e2 : Real.exp (κ * q) ≤ Real.exp (κ * |quadQ b w|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hQ.le hκ)
      have key : Real.exp (-s ^ 2) * Real.exp (s * (s - 4 * s * q)) * Real.exp (κ * q) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add, hκdef]
        rw [show -s ^ 2 + s * (s - 4 * s * q) + 4 * s ^ 2 * q = 0 by ring, Real.exp_zero]
      simp only [F, K]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      calc q ^ 2 = Real.exp (-s ^ 2) * Real.exp (s * (s - 4 * s * q)) * Real.exp (κ * q) * q ^ 2 := by
            rw [key, one_mul]
        _ ≤ Real.exp (-s ^ 2) * Real.exp (s * linW a w) * Real.exp (κ * |quadQ b w|) *
              quadQ b w ^ 2 := by gcongr
        _ = _ := by ring
    · rw [Set.indicator_of_not_mem hw]
      exact mul_nonneg hK (Set.indicator_nonneg (fun w _ => by positivity) w)
  have hE : (sample ν n).real E = ∫ w, E.indicator (fun _ => (1 : ℝ)) w ∂sample ν n := by
    rw [integral_indicator hEm, setIntegral_const, smul_eq_mul, mul_one]
  rw [hE]
  refine (integral_mono_of_nonneg (ae_of_all _ fun w => Set.indicator_nonneg (fun _ _ => zero_le_one) w)
    (iAF.const_mul K) (ae_of_all _ hpt)).trans ?_
  rw [integral_const_mul]
  have hPA : ∀ μ, |μ| ≤ ε + κ → ((sample ν n).tilted (splitTilt s μ a b)).real A ≤ Cc :=
    fun μ _ => split_concentration ν weights s μ a b r J hJ hc hu₁ hSJ hdampT hθ ha Is hIs hI
      (by positivity) s
  have main := split_sq_exp_set_le ν weights s a b hε hκ hCc hrow A hA hPA
  calc K * ∫ w, A.indicator F w ∂sample ν n ≤ K * (Cc * _) := mul_le_mul_of_nonneg_left main hK
    _ = _ := by ring

/-- The weighted-moment factor of a shell. -/
def shellW (ν : ProbabilityMeasure ℝ) (B s ε : ℝ) (a b : Vec n) : ℝ :=
  (Real.exp (4 * s ^ 2 * quadMean2 ν s a b) + Real.exp (-(4 * s ^ 2 * quadMean2 ν s a b))) *
    (8 / ε ^ 2 * Real.exp ((ε + 4 * s ^ 2) ^ 2 * ((B ^ 2 + 1) ^ 2 * ∑ i, b i ^ 4)) +
      2 * quadMean2 ν s a b ^ 2 * Real.exp ((4 * s ^ 2) ^ 2 * ((B ^ 2 + 1) ^ 2 * ∑ i, b i ^ 4)))

theorem shellW_nonneg (ν : ProbabilityMeasure ℝ) (B s ε : ℝ) (a b : Vec n) :
    0 ≤ shellW ν B s ε a b := by unfold shellW; positivity

/-- Rows kept by a half. -/
def restrictVec (I : Finset (Fin n)) (a : Vec n) : Vec n := fun i => if i ∈ I then a i else 0

theorem quadQ_split (I : Finset (Fin n)) (a w : Vec n) :
    quadQ a w = quadQ (restrictVec I a) w + quadQ (restrictVec Iᶜ a) w := by
  unfold quadQ restrictVec
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ I <;> simp [h]

theorem restrictVec_zero (I : Finset (Fin n)) (a : Vec n) : ∀ i ∈ Iᶜ, restrictVec I a i = 0 :=
  fun i hi => by simp only [restrictVec, if_neg (Finset.mem_compl.mp hi)]

theorem restrictVec_compl_zero (I : Finset (Fin n)) (a : Vec n) :
    ∀ i ∈ I, restrictVec Iᶜ a i = 0 :=
  fun i hi => by simp [restrictVec, hi]

/-- **Core.** -/
theorem core_le (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (a : Vec n)
    {s q c u₁ T₀ Ξ : ℝ} (hs : 0 < s) (hq : 0 < q) (hc : 0 < c) (hu₁ : 0 < u₁)
    (hS : 0 < ∑ i, a i ^ 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθ : ∀ i, |s * a i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * a i ^ 2 ≤ u₁ ^ 2)
    (Is : Finset (Fin n)) (hI : ∀ i ∈ Is, u₁ ≤ Ξ * |a i|) :
    (sample ν n).real {w | |liftSum a (fun i => -s * a i ^ 2 / 2) w - s| ≤ 8 * s * q ^ 2 ∧
        s - 4 * s * q ≤ linW a w} ≤
      (∏ i, tiltNorm ν (s * a i)) * Real.exp (-(s * (s - 4 * s * q))) *
        (Real.exp (1 / 2) * (8 * s * q ^ 2 / Real.sqrt (2 * (c * ∑ i, a i ^ 2)) +
          Real.exp (-(c * u₁ ^ 2)) ^ Is.card)) := by
  set r : Vec n := fun i => -s * a i ^ 2 / 2
  set E := {w : Vec n | |liftSum a r w - s| ≤ 8 * s * q ^ 2 ∧ s - 4 * s * q ≤ linW a w}
  have hEm : MeasurableSet E :=
    (measurableSet_le ((liftSum_measurable a r).sub_const s).abs measurable_const).inter
      (measurableSet_le measurable_const (linW_measurable a))
  have hu := untilt_le ν weights s a hs.le E hEm (fun w hw => hw.2)
  haveI := isProbabilityMeasure_tilted (μ := sample ν n) (exp_linW_integrable ν weights s a)
  have hmono : ((sample ν n).tilted (fun w => s * linW a w)).real E ≤
      ((sample ν n).tilted (fun w => s * linW a w)).real {w | |liftSum a r w - s| ≤ 8 * s * q ^ 2} :=
    measureReal_mono (fun w hw => hw.1)
  have hc' := tilted_lift_concentration ν weights a r s hc hu₁ hS hdampT hθ ha Is hI
    (by positivity : 0 < 8 * s * q ^ 2) s
  have hpos : 0 ≤ (∏ i, tiltNorm ν (s * a i)) * Real.exp (-(s * (s - 4 * s * q))) :=
    mul_nonneg (tiltNorm_prod_pos ν weights s a).le (Real.exp_pos _).le
  exact hu.trans (mul_le_mul_of_nonneg_left (hmono.trans hc') hpos)

/-- **Quadratic tail of a half.** -/
theorem half_tail (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (hB : 0 ≤ B)
    (b : Vec n) {M : ℝ} (hM : 0 < M) (hMa : ∀ i, b i ^ 2 ≤ M) (h4 : ∑ i, b i ^ 4 ≤ M) :
    (sample ν n).real {w | 1 / 2 < |quadQ b w|} ≤
      2 * Real.exp (-(1 / (16 * ((B ^ 2 + 1) ^ 2 * M)))) := by
  set A₂ := (B ^ 2 + 1) ^ 2
  have hA₂ : 0 < A₂ := by positivity
  set lam := 1 / (4 * (A₂ * M))
  have hlam : 0 ≤ lam := by positivity
  have hB1 : 1 ≤ B ^ 2 + 1 := by nlinarith [sq_nonneg B]
  have hlB : ∀ i, |lam * b i ^ 2| * (B ^ 2 + 1) ≤ 1 := fun i => by
    rw [abs_of_nonneg (by positivity)]
    calc lam * b i ^ 2 * (B ^ 2 + 1) ≤ lam * M * (B ^ 2 + 1) := by gcongr; exact hMa i
      _ = 1 / (4 * (B ^ 2 + 1)) := by simp only [lam, A₂]; field_simp; ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have q1 := quad_tail_h ν weights b (h := 1 / 2) hlam
  have f1 := quad_mgf_le ν weights hB 0 lam b (fun i => by simp) hlB
  have f2 := quad_mgf_le ν weights hB 0 (-lam) b (fun i => by simp) (fun i => by
    rw [neg_mul, abs_neg]; exact hlB i)
  simp only [zero_mul, tiltNorm_zero, prod_const_one, one_mul, abs_zero, mul_zero, add_zero,
    neg_sq] at f1 f2
  simp only [zero_mul, zero_add] at q1 f1 f2
  have hexp : -(lam * (1 / 2)) + lam ^ 2 * A₂ * ∑ i, b i ^ 4 ≤ -(1 / (16 * (A₂ * M))) := by
    have : lam ^ 2 * A₂ * ∑ i, b i ^ 4 ≤ lam ^ 2 * A₂ * M := by gcongr
    have e : lam ^ 2 * A₂ * M = 1 / (16 * (A₂ * M)) := by simp only [lam]; field_simp; ring
    have e' : lam * (1 / 2) = 2 * (1 / (16 * (A₂ * M))) := by simp only [lam]; field_simp; ring
    linarith
  refine q1.trans ?_
  calc Real.exp (-(lam * (1 / 2))) * ((∫ w, Real.exp (lam * quadQ b w) ∂sample ν n) +
        ∫ w, Real.exp (-lam * quadQ b w) ∂sample ν n) ≤
      Real.exp (-(lam * (1 / 2))) * (2 * Real.exp (lam ^ 2 * A₂ * ∑ i, b i ^ 4)) := by
        gcongr
        simp only [A₂]; linarith [f1, f2]
    _ = 2 * Real.exp (-(lam * (1 / 2)) + lam ^ 2 * A₂ * ∑ i, b i ^ 4) := by
        rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)

/-- On the strip, if both halves satisfy `|Q_H| ≤ 2q` with `q ≤ 1/4`, the window is `8sq²` and
`Σ aᵢwᵢ ≥ s - 4sq`. -/
theorem strip_window (I : Finset (Fin n)) (a w : Vec n) {s q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hq4 : q ≤ 1 / 4)
    (hw : |liftSum a (fun i => -s * a i ^ 2 / 2) w - s| ≤ s * quadQ a w ^ 2 / 2)
    (h1 : |quadQ (restrictVec I a) w| ≤ 2 * q) (h2 : |quadQ (restrictVec Iᶜ a) w| ≤ 2 * q) :
    |liftSum a (fun i => -s * a i ^ 2 / 2) w - s| ≤ 8 * s * q ^ 2 ∧
      s - 4 * s * q ≤ linW a w := by
  have hQ : |quadQ a w| ≤ 4 * q := by
    rw [quadQ_split I a w]
    exact (abs_add _ _).trans (by linarith)
  have hQ2 : quadQ a w ^ 2 ≤ 16 * q ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (quadQ a w)]
  have hwin : s * quadQ a w ^ 2 / 2 ≤ 8 * s * q ^ 2 := by nlinarith
  refine ⟨hw.trans hwin, ?_⟩
  rw [linW_eq_lift a s w]
  have a1 := (abs_le.mp (hw.trans hwin)).1
  have a2 := (abs_le.mp hQ).1
  have : s / 2 * (-(4 * q)) ≤ s / 2 * quadQ a w := mul_le_mul_of_nonneg_left a2 (by linarith)
  have hqq : 8 * s * q ^ 2 ≤ 2 * s * q := by
    nlinarith [mul_nonneg (mul_nonneg hs hq) (by linarith : (0:ℝ) ≤ 1 / 4 - q)]
  linarith

theorem shell_term_le {E q X ρ P L s : ℝ} (hE : 0 ≤ E) (hq : 0 < q) (hρ : 0 ≤ ρ) (hP : 0 ≤ P)
    (hL : 1 / q ^ 2 ≤ L) :
    E / q ^ 2 * (Real.exp (1 / 2) * (8 * s * q ^ 2 / X + ρ)) * P ≤
      E * Real.exp (1 / 2) * (8 * s / X + L * ρ) * P := by
  have e : E / q ^ 2 * (Real.exp (1 / 2) * (8 * s * q ^ 2 / X + ρ)) =
      E * Real.exp (1 / 2) * (8 * s / X + 1 / q ^ 2 * ρ) := by
    field_simp; ring
  rw [e]
  gcongr

/-- The strip of one column. -/
def colStrip (a : Vec n) (s : ℝ) : Set (Vec n) :=
  {w | |liftSum a (fun i => -s * a i ^ 2 / 2) w - s| ≤ s * quadQ a w ^ 2 / 2}

/-- **Covering of the strip by tails, core and shells.** -/
theorem colStrip_cover (I : Finset (Fin n)) (a : Vec n) {s : ℝ} (hs : 0 ≤ s) (K : ℕ)
    (hK : 1 ≤ K) :
    colStrip a s ⊆ {w | 1 / 2 < |quadQ (restrictVec I a) w|} ∪
      {w | 1 / 2 < |quadQ (restrictVec Iᶜ a) w|} ∪
      {w | |liftSum a (fun i => -s * a i ^ 2 / 2) w - s| ≤ 8 * s * ((1 / 2) ^ (K + 1)) ^ 2 ∧
        s - 4 * s * (1 / 2) ^ (K + 1) ≤ linW a w} ∪
      ⋃ k ∈ Finset.Ico 1 K,
        ({w | |liftSum a (fun i => -s * a i ^ 2 / 2) w - s| ≤ 8 * s * ((1 / 2) ^ (k + 1)) ^ 2 ∧
          s - 4 * s * (1 / 2) ^ (k + 1) ≤ linW a w ∧
          (1 / 2) ^ (k + 1) < |quadQ (restrictVec I a) w|} ∪
        {w | |liftSum a (fun i => -s * a i ^ 2 / 2) w - s| ≤ 8 * s * ((1 / 2) ^ (k + 1)) ^ 2 ∧
          s - 4 * s * (1 / 2) ^ (k + 1) ≤ linW a w ∧
          (1 / 2) ^ (k + 1) < |quadQ (restrictVec Iᶜ a) w|}) := by
  intro w hw
  simp only [colStrip, Set.mem_setOf_eq] at hw
  set x := |quadQ (restrictVec I a) w|
  set y := |quadQ (restrictVec Iᶜ a) w|
  by_cases h1 : 1 / 2 < x
  · left; left; left; exact h1
  by_cases h2 : 1 / 2 < y
  · left; left; right; exact h2
  push_neg at h1 h2
  have hhalf : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ k := fun k => by positivity
  by_cases hc : x ≤ (1 / 2) ^ K ∧ y ≤ (1 / 2) ^ K
  · left; right
    have hq4 : ((1 : ℝ) / 2) ^ (K + 1) ≤ 1 / 4 := by
      calc ((1 : ℝ) / 2) ^ (K + 1) ≤ (1 / 2) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    have e2 : 2 * ((1 : ℝ) / 2) ^ (K + 1) = (1 / 2) ^ K := by rw [pow_succ]; ring
    exact strip_window I a w hs (hhalf _).le hq4 hw (by rw [e2]; exact hc.1) (by rw [e2]; exact hc.2)
  · right
    have hex : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) < max x y := by
      refine ⟨K - 1, ?_⟩
      rw [show K - 1 + 1 = K by omega]
      rw [not_and_or] at hc; push_neg at hc
      rcases hc with h | h
      · exact h.trans_le (le_max_left _ _)
      · exact h.trans_le (le_max_right _ _)
    classical
    set k₀ := Nat.find hex
    have hk₀ : (1 / 2 : ℝ) ^ (k₀ + 1) < max x y := Nat.find_spec hex
    have hk₀K : k₀ ≤ K - 1 := Nat.find_min' hex (by
      rw [show K - 1 + 1 = K by omega]
      rw [not_and_or] at hc; push_neg at hc
      rcases hc with h | h
      · exact h.trans_le (le_max_left _ _)
      · exact h.trans_le (le_max_right _ _))
    have hk1 : 1 ≤ k₀ := by
      by_contra h0
      push_neg at h0
      have : k₀ = 0 := by omega
      rw [this] at hk₀
      have : max x y ≤ 1 / 2 := max_le h1 h2
      norm_num at hk₀
      rcases hk₀ with h | h <;> linarith
    have hprev : max x y ≤ (1 / 2 : ℝ) ^ k₀ := by
      have := Nat.find_min hex (show k₀ - 1 < k₀ by omega)
      push_neg at this
      rwa [show k₀ - 1 + 1 = k₀ by omega] at this
    have hq4 : ((1 : ℝ) / 2) ^ (k₀ + 1) ≤ 1 / 4 := by
      calc ((1 : ℝ) / 2) ^ (k₀ + 1) ≤ (1 / 2) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    have e2 : 2 * ((1 : ℝ) / 2) ^ (k₀ + 1) = (1 / 2) ^ k₀ := by rw [pow_succ]; ring
    have hw' := strip_window I a w hs (hhalf _).le hq4 hw
      (by rw [e2]; exact (le_max_left _ _).trans hprev)
      (by rw [e2]; exact (le_max_right _ _).trans hprev)
    rw [Set.mem_iUnion₂]
    refine ⟨k₀, Finset.mem_Ico.mpr ⟨hk1, by omega⟩, ?_⟩
    rcases lt_max_iff.mp hk₀ with h | h
    · left; exact ⟨hw'.1, hw'.2, h⟩
    · right; exact ⟨hw'.1, hw'.2, h⟩

theorem restrictVec_sq_le (I : Finset (Fin n)) (a : Vec n) (i : Fin n) :
    restrictVec I a i ^ 2 ≤ a i ^ 2 := by
  unfold restrictVec; split_ifs <;> simp [sq_nonneg]

theorem restrictVec_quart_le (I : Finset (Fin n)) (a : Vec n) :
    ∑ i, restrictVec I a i ^ 4 ≤ ∑ i, a i ^ 4 :=
  sum_le_sum fun i _ => by
    unfold restrictVec; split_ifs <;> simp [pow_nonneg, sq_nonneg]; positivity

/-- **(W4) strip bound for one column.** Tails of the two halves, the core and `K - 1` dyadic
shells, each shell paid on the half where `Q` is large and concentrated on the other half. -/
theorem colStrip_le (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (hB : 0 ≤ B)
    (a : Vec n) (I : Finset (Fin n)) {s ε c u₁ T₀ Ξ M : ℝ} (K : ℕ) (hK : 1 ≤ K)
    (hs : 0 < s) (hε : 0 < ε) (hc : 0 < c) (hu₁ : 0 < u₁) (hM : 0 < M)
    (hS : 0 < ∑ i, a i ^ 2) (hSI : 0 < ∑ i ∈ I, a i ^ 2) (hSII : 0 < ∑ i ∈ Iᶜ, a i ^ 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθ : ∀ i, |s * a i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * a i ^ 2 ≤ u₁ ^ 2)
    (Is₁ Is₂ : Finset (Fin n)) (hIs₁ : Is₁ ⊆ Iᶜ) (hIs₂ : Is₂ ⊆ I)
    (hI₁ : ∀ i ∈ Is₁, u₁ ≤ Ξ * |a i|) (hI₂ : ∀ i ∈ Is₂, u₁ ≤ Ξ * |a i|)
    (hrow : ∀ i, (ε + 4 * s ^ 2) * a i ^ 2 * (B ^ 2 + 1) ≤ 1)
    (hMa : ∀ i, a i ^ 2 ≤ M) (h4 : ∑ i, a i ^ 4 ≤ M) :
    (sample ν n).real (colStrip a s) ≤
      4 * Real.exp (-(1 / (16 * ((B ^ 2 + 1) ^ 2 * M)))) +
      (∏ i, tiltNorm ν (s * a i)) * Real.exp (-(s * (s - 4 * s * (1 / 2) ^ (K + 1)))) *
        (Real.exp (1 / 2) * (8 * s * ((1 / 2) ^ (K + 1)) ^ 2 / Real.sqrt (2 * (c * ∑ i, a i ^ 2)) +
          Real.exp (-(c * u₁ ^ 2)) ^ Is₁.card)) +
      K * (Real.exp (-s ^ 2) * Real.exp (1 / 2) *
        ((8 * s / Real.sqrt (2 * (c * ∑ i ∈ Iᶜ, a i ^ 2)) +
            4 ^ K * Real.exp (-(c * u₁ ^ 2)) ^ Is₁.card) *
          ((∏ i, tiltNorm ν (s * a i)) * shellW ν B s ε a (restrictVec I a)) +
        (8 * s / Real.sqrt (2 * (c * ∑ i ∈ I, a i ^ 2)) +
            4 ^ K * Real.exp (-(c * u₁ ^ 2)) ^ Is₂.card) *
          ((∏ i, tiltNorm ν (s * a i)) * shellW ν B s ε a (restrictVec Iᶜ a)))) := by
  set Z := ∏ i, tiltNorm ν (s * a i)
  have hZ : 0 < Z := tiltNorm_prod_pos ν weights s a
  set aI := restrictVec I a
  set aJ := restrictVec Iᶜ a
  have hcov := colStrip_cover I a hs.le K hK
  have hrowI : ∀ i, (ε + 4 * s ^ 2) * aI i ^ 2 * (B ^ 2 + 1) ≤ 1 := fun i =>
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (restrictVec_sq_le I a i)
      (by positivity)) (by positivity)) (hrow i)
  have hrowJ : ∀ i, (ε + 4 * s ^ 2) * aJ i ^ 2 * (B ^ 2 + 1) ≤ 1 := fun i =>
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (restrictVec_sq_le Iᶜ a i)
      (by positivity)) (by positivity)) (hrow i)
  have t1 := half_tail ν weights hB aI hM (fun i => (restrictVec_sq_le I a i).trans (hMa i))
    ((restrictVec_quart_le I a).trans h4)
  have t2 := half_tail ν weights hB aJ hM (fun i => (restrictVec_sq_le Iᶜ a i).trans (hMa i))
    ((restrictVec_quart_le Iᶜ a).trans h4)
  have co := core_le ν weights a (q := (1 / 2) ^ (K + 1)) hs (by positivity) hc hu₁ hS hdampT hθ ha
    Is₁ hI₁
  set TI := Real.exp (-s ^ 2) * Real.exp (1 / 2) *
    (8 * s / Real.sqrt (2 * (c * ∑ i ∈ Iᶜ, a i ^ 2)) +
      4 ^ K * Real.exp (-(c * u₁ ^ 2)) ^ Is₁.card) * (Z * shellW ν B s ε a aI)
  set TJ := Real.exp (-s ^ 2) * Real.exp (1 / 2) *
    (8 * s / Real.sqrt (2 * (c * ∑ i ∈ I, a i ^ 2)) +
      4 ^ K * Real.exp (-(c * u₁ ^ 2)) ^ Is₂.card) * (Z * shellW ν B s ε a aJ)
  have hTI : 0 ≤ TI := by
    have := shellW_nonneg ν B s ε a aI; positivity
  have hTJ : 0 ≤ TJ := by
    have := shellW_nonneg ν B s ε a aJ; positivity
  have hq : ∀ k ∈ Finset.Ico 1 K, 1 / (((1 : ℝ) / 2) ^ (k + 1)) ^ 2 ≤ 4 ^ K := fun k hk => by
    have hk' := Finset.mem_Ico.mp hk
    have e : (1 : ℝ) / (((1 : ℝ) / 2) ^ (k + 1)) ^ 2 = 4 ^ (k + 1) := by
      rw [one_div_pow, div_pow, one_pow, one_div_one_div, ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [e]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have sh : ∀ k ∈ Finset.Ico 1 K,
      (sample ν n).real
        ({w | |liftSum a (fun i => -s * a i ^ 2 / 2) w - s| ≤ 8 * s * ((1 / 2) ^ (k + 1)) ^ 2 ∧
          s - 4 * s * (1 / 2) ^ (k + 1) ≤ linW a w ∧
          (1 / 2) ^ (k + 1) < |quadQ (restrictVec I a) w|} ∪
        {w | |liftSum a (fun i => -s * a i ^ 2 / 2) w - s| ≤ 8 * s * ((1 / 2) ^ (k + 1)) ^ 2 ∧
          s - 4 * s * (1 / 2) ^ (k + 1) ≤ linW a w ∧
          (1 / 2) ^ (k + 1) < |quadQ (restrictVec Iᶜ a) w|}) ≤ TI + TJ := fun k hk => by
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · have h := shell_le ν weights a aI Iᶜ (restrictVec_zero I a) (q := (1 / 2) ^ (k + 1)) hs
        (by positivity) hε hc hu₁ hSII hdampT hθ ha Is₁ hIs₁ hI₁ hrowI
      refine h.trans ?_
      have e : (∏ i, tiltNorm ν (s * a i)) *
          (Real.exp (4 * s ^ 2 * quadMean2 ν s a aI) +
            Real.exp (-(4 * s ^ 2 * quadMean2 ν s a aI))) *
          (8 / ε ^ 2 * Real.exp ((ε + 4 * s ^ 2) ^ 2 * ((B ^ 2 + 1) ^ 2 * ∑ i, aI i ^ 4)) +
            2 * quadMean2 ν s a aI ^ 2 *
              Real.exp ((4 * s ^ 2) ^ 2 * ((B ^ 2 + 1) ^ 2 * ∑ i, aI i ^ 4))) =
          Z * shellW ν B s ε a aI := by unfold shellW; ring
      rw [e, ← mul_assoc]
      exact shell_term_le (Real.exp_pos _).le (by positivity) (pow_nonneg (Real.exp_pos _).le Is₁.card)
        (mul_nonneg hZ.le (shellW_nonneg _ _ _ _ _ _)) (hq k hk)
    · have h := shell_le ν weights a aJ I (restrictVec_compl_zero I a) (q := (1 / 2) ^ (k + 1)) hs
        (by positivity) hε hc hu₁ hSI hdampT hθ ha Is₂ hIs₂ hI₂ hrowJ
      refine h.trans ?_
      have e : (∏ i, tiltNorm ν (s * a i)) *
          (Real.exp (4 * s ^ 2 * quadMean2 ν s a aJ) +
            Real.exp (-(4 * s ^ 2 * quadMean2 ν s a aJ))) *
          (8 / ε ^ 2 * Real.exp ((ε + 4 * s ^ 2) ^ 2 * ((B ^ 2 + 1) ^ 2 * ∑ i, aJ i ^ 4)) +
            2 * quadMean2 ν s a aJ ^ 2 *
              Real.exp ((4 * s ^ 2) ^ 2 * ((B ^ 2 + 1) ^ 2 * ∑ i, aJ i ^ 4))) =
          Z * shellW ν B s ε a aJ := by unfold shellW; ring
      rw [e, ← mul_assoc]
      exact shell_term_le (Real.exp_pos _).le (by positivity) (pow_nonneg (Real.exp_pos _).le Is₂.card)
        (mul_nonneg hZ.le (shellW_nonneg _ _ _ _ _ _)) (hq k hk)
  have hU := (measureReal_biUnion_finset_le (μ := sample ν n) (Finset.Ico 1 K) _).trans
    (sum_le_sum sh)
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at hU
  have hK' : ((K - 1 : ℕ) : ℝ) * (TI + TJ) ≤ K * (TI + TJ) :=
    mul_le_mul_of_nonneg_right (by norm_cast; omega) (by positivity)
  refine (measureReal_mono hcov).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  have u1 := measureReal_union_le (μ := sample ν n)
    ({w | 1 / 2 < |quadQ (restrictVec I a) w|} ∪ {w | 1 / 2 < |quadQ (restrictVec Iᶜ a) w|})
    {w | |liftSum a (fun i => -s * a i ^ 2 / 2) w - s| ≤ 8 * s * ((1 / 2) ^ (K + 1)) ^ 2 ∧
        s - 4 * s * (1 / 2) ^ (K + 1) ≤ linW a w}
  have u2 := measureReal_union_le (μ := sample ν n)
    {w | 1 / 2 < |quadQ (restrictVec I a) w|} {w | 1 / 2 < |quadQ (restrictVec Iᶜ a) w|}
  have eK : K * (TI + TJ) = K * (Real.exp (-s ^ 2) * Real.exp (1 / 2) *
        ((8 * s / Real.sqrt (2 * (c * ∑ i ∈ Iᶜ, a i ^ 2)) +
            4 ^ K * Real.exp (-(c * u₁ ^ 2)) ^ Is₁.card) * (Z * shellW ν B s ε a aI) +
        (8 * s / Real.sqrt (2 * (c * ∑ i ∈ I, a i ^ 2)) +
            4 ^ K * Real.exp (-(c * u₁ ^ 2)) ^ Is₂.card) * (Z * shellW ν B s ε a aJ))) := by
    simp only [TI, TJ]; ring
  linarith [u1, u2, t1, t2, co, hU, hK', eK]

end Section811
end OrdinaryWildThreeHalves
