/-
  Theorem 4.2 (coverage of the double wild critical value) on top of the verified
  Theorem 4.1 development `OrdinaryWildThreeHalves`.

  Proved here, with no `sorry`:
  * the double wild objects of Algorithm 5 in the Theorem 4.1 notation (`calib`, `calibLevel`,
    `doubleCoverage`) and the statement `DoubleCoverageClaim` of Theorem 4.2;
  * `w5_quantile`: (W5) of Lemma 8.12.1, the inversion of a fitted-CDF rank expansion about
    `t = G⁻¹(b)` into a statistic-unit quantile expansion (atoms allowed);
  * `levelInv_bracket`: Lemma 8.1.8 for the calibrated level (the inversion in Lemma 8.12.1);
  * `calib_expansion`: §8.13 Step 2, the calibration-map expansion from the inner (W5), the
    moved inner experiment (8.12.1) and the inner crossing widths;
  * `final_level_transfer`: §8.13 Step 3, the outer decision at a bracketing level from the
    outer (W5), the moved outer experiment (W7) and the outer crossing widths;
  * `double_coverage_of_signed_inputs`: the sandwich of Step 3, and the final theorem.

  Assumed (the hypotheses of `SignedInputs`), each named by the paper step that supplies it:
  * `inner_rank`, `outer_rank`  — Lemma 8.11.2 + (W3): the fitted CDF expansions in rank units;
  * `inner_moved`, `outer_moved` — §8.11.1 / (W6)–(W7) / (8.12.1): the moved experiments,
    where the signed coefficient `ε Bᴳ` appears and (for the outer one) cancels;
  * crossing, exceptional-event and gate bounds — Lemma 8.11.3 and Lemmas 8.13.1–8.13.4.
-/
import SelfNormalized.OrdinaryWildThreeHalves
import Mathlib.Algebra.Order.Chebyshev

open MeasureTheory Real

noncomputable section

namespace OrdinaryWildThreeHalves
namespace DoubleWild

variable {n p : ℕ}

/-! ## Algorithm 5 in the Theorem 4.1 notation -/

/-- Algorithm 5, step 2: `K_{x,W}(b) = P_W{M⁺(x*) ≤ c⁺_{b,W}(x*) | x}`. -/
def calib [NeZero p] (ν : ProbabilityMeasure ℝ) (x : Rows n p) (b : ℝ) : ℝ :=
  (sample ν n).real {w | score (resample x w) ≤ quantile (fitCDF ν (resample x w)) b}

/-- `inf {b ∈ I_{η/2} : K(b) ≥ a}`, using `1 − η/2` for the empty set. -/
def levelInv (K : ℝ → ℝ) (η a : ℝ) : ℝ :=
  open Classical in
  if ({b ∈ Set.Icc (η / 2) (1 - η / 2) | a ≤ K b} : Set ℝ).Nonempty then
    sInf {b ∈ Set.Icc (η / 2) (1 - η / 2) | a ≤ K b}
  else 1 - η / 2

/-- The calibrated level `b⁺_{a,W}(x)`. -/
def calibLevel [NeZero p] (ν : ProbabilityMeasure ℝ) (η : ℝ) (x : Rows n p) (a : ℝ) : ℝ :=
  levelInv (calib ν x) η a

/-- Acceptance probability of the double wild rule; `e₂⁺(a) = doubleCoverage − a`. -/
def doubleCoverage [NeZero p] (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ)
    (η a : ℝ) : ℝ :=
  (sample P n).real {x | score x ≤ quantile (fitCDF ν x) (calibLevel ν η x a)}

/-- `r = D²/n` with `D = log(enp) = logSize n p`. -/
def rate2 (n p : ℕ) : ℝ := logSize n p ^ 2 / n

/-- Projected Cramér condition (C) for `(Y_J, Y_J² − 1)`, `1 ≤ |J| ≤ ⌈C* log(en)⌉`
(rows standardized as in `dataClass`). -/
def ProjCramer (P : ProbabilityMeasure (Vec p)) (Cstar bC ρ : ℝ) (n : ℕ) : Prop :=
  ∀ J : Finset (Fin p), J.Nonempty → J.card ≤ ⌈Cstar * log (exp 1 * n)⌉₊ →
    ∀ s t : Vec p, bC ≤ √(∑ j ∈ J, (s j ^ 2 + t j ^ 2)) →
      ‖∫ y, Complex.exp (Complex.I * ((∑ j ∈ J, (s j * y j + t j * (y j ^ 2 - 1)) : ℝ) : ℂ))
        ∂(P : Measure (Vec p))‖ ≤ ρ

/-- Hypothesis (M): (4.2) plus `EW³ = 1` and a Lebesgue density. -/
def skewWeightClass (ν : ProbabilityMeasure ℝ) (B : ℝ) : Prop :=
  weightClass ν B ∧ (∫ w, w ^ 3 ∂(ν : Measure ℝ)) = 1 ∧ (ν : Measure ℝ) ≪ volume

/-- **Theorem 4.2** (pointwise in `a`, equivalent to the `‖·‖_η` form): under (4.6) and (M),
uniformly for `1 ≤ p ≤ exp(n^β)`, `|e₂⁺(a)| ≤ C D²/n`. -/
def DoubleCoverageClaim (β M κ K B η Cstar bC ρ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
    (ν : ProbabilityMeasure ℝ), dataClass P M κ K → ProjCramer P Cstar bC ρ n →
    skewWeightClass ν B → (p : ℝ) ≤ exp ((n : ℝ) ^ β) →
    ∀ a ∈ Set.Icc η (1 - η), |doubleCoverage (n := n) P ν η a - a| ≤ C * rate2 n p

/-! ## The exact conditional quantile is monotone in the level -/

theorem abs_column_le (x : Rows n p) (j : Fin p) : |column x j| ≤ √(n : ℝ) := by
  unfold column
  set s := ∑ i, x i j
  set q := ∑ i, x i j ^ 2
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hq.eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero, div_zero, abs_zero]; exact Real.sqrt_nonneg _
  · have hCS : s ^ 2 ≤ (n : ℝ) * q := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => x i j)
      simpa [s, q] using this
    have hsq : 0 < √q := Real.sqrt_pos.mpr hpos
    rw [abs_div, abs_of_pos hsq, div_le_iff₀ hsq, ← Real.sqrt_mul (Nat.cast_nonneg n)]
    exact Real.abs_le_sqrt hCS

theorem abs_score_le [NeZero p] (x : Rows n p) : |score x| ≤ √(n : ℝ) := by
  unfold score
  rw [abs_le]
  constructor
  · exact le_trans (abs_le.mp (abs_column_le x 0)).1
      (Finset.le_sup' (column x) (Finset.mem_univ _))
  · exact Finset.sup'_le _ _ fun j _ => (abs_le.mp (abs_column_le x j)).2

theorem quantile_fitCDF_mono [NeZero p] (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    {b b' : ℝ} (hb : 0 < b) (hbb' : b ≤ b') (hb' : b' ≤ 1) :
    quantile (fitCDF ν x) b ≤ quantile (fitCDF ν x) b' := by
  unfold quantile
  apply csInf_le_csInf
  · refine ⟨-√(n : ℝ), fun t ht => ?_⟩
    by_contra h
    push_neg at h
    have hempty : {w : Vec n | score (resample x w) ≤ t} = ∅ := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le h (abs_le.mp (abs_score_le _)).1
    have : fitCDF ν x t = 0 := by simp [fitCDF, hempty]
    simp only [Set.mem_setOf_eq] at ht
    linarith
  · refine ⟨√(n : ℝ), ?_⟩
    have huniv : {w : Vec n | score (resample x w) ≤ √(n : ℝ)} = Set.univ := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact (abs_le.mp (abs_score_le _)).2
    show b' ≤ fitCDF ν x √(n : ℝ)
    simp [fitCDF, huniv, hb']
  · intro t ht
    simp only [Set.mem_setOf_eq] at ht ⊢
    linarith

/-! ## (W5): inverting a fitted-CDF rank expansion (Lemma 8.12.1, first display) -/

/-- (W5). If the fitted CDF is within `E > 0` (rank units) of the shifted reference
`u ↦ G(u + h)` at the two test thresholds, and `G` has slope at least `f₀` on the two
half-windows of length `d = 2E/f₀` around `t` with `G(t) = b`, then
`|c_b − (t − h)| ≤ 2E/f₀`. Atoms are allowed. -/
theorem w5_quantile {F G : ℝ → ℝ} (hF : Monotone F) {b t h E f₀ : ℝ}
    (hE : 0 < E) (hf : 0 < f₀) (hGt : G t = b)
    (slopeR : G t + f₀ * (2 * E / f₀) ≤ G (t + 2 * E / f₀))
    (slopeL : G (t - 2 * E / f₀) ≤ G t - f₀ * (2 * E / f₀))
    (rankR : |F (t - h + 2 * E / f₀) - G (t - h + 2 * E / f₀ + h)| ≤ E)
    (rankL : |F (t - h - 2 * E / f₀) - G (t - h - 2 * E / f₀ + h)| ≤ E) :
    |quantile F b - (t - h)| ≤ 2 * E / f₀ := by
  have hd : f₀ * (2 * E / f₀) = 2 * E := by field_simp
  rw [hd] at slopeR slopeL
  have eR : t - h + 2 * E / f₀ + h = t + 2 * E / f₀ := by ring
  have eL : t - h - 2 * E / f₀ + h = t - 2 * E / f₀ := by ring
  rw [eR] at rankR
  rw [eL] at rankL
  have br := quantile_bracket hF (a := b) (lo := t - h - 2 * E / f₀) (hi := t - h + 2 * E / f₀)
    (by linarith [(abs_le.mp rankL).2]) (by linarith [(abs_le.mp rankR).1])
  rw [abs_le]
  constructor <;> linarith [br.1, br.2]

/-! ## Lemma 8.1.8 for the calibrated level -/

theorem levelInv_bracket (K h : ℝ → ℝ) {η a u v : ℝ}
    (ha : a ∈ Set.Icc η (1 - η)) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 4) (hv : 0 ≤ v)
    (hgate : u + 2 * (v + u ^ 2) ≤ η / 2)
    (hK : ∀ b ∈ Set.Icc (η / 2) (1 - η / 2), |K b - b - h b| ≤ v)
    (hh : ∀ b ∈ Set.Icc (η / 2) (1 - η / 2), |h b| ≤ u)
    (hlip : ∀ b ∈ Set.Icc (η / 2) (1 - η / 2), ∀ c ∈ Set.Icc (η / 2) (1 - η / 2),
      |h b - h c| ≤ u * |b - c|) :
    a - h a - 2 * (v + u ^ 2) ≤ levelInv K η a ∧ levelInv K η a ≤ a - h a + 2 * (v + u ^ 2) := by
  set d := 2 * (v + u ^ 2) with hd
  set S : Set ℝ := {b ∈ Set.Icc (η / 2) (1 - η / 2) | a ≤ K b} with hS
  have hd0 : 0 ≤ d := by positivity
  have hη : 0 ≤ η := by nlinarith [sq_nonneg u]
  obtain ⟨ha1, ha2⟩ := ha
  have haI : a ∈ Set.Icc (η / 2) (1 - η / 2) := ⟨by linarith, by linarith⟩
  have hha := abs_le.mp (hh a haI)
  set bp := a - h a + d with hbp
  have hbpI : bp ∈ Set.Icc (η / 2) (1 - η / 2) := ⟨by linarith [hha.2], by linarith [hha.1]⟩
  have hbpS : bp ∈ S := by
    refine ⟨hbpI, ?_⟩
    have h1 := abs_le.mp (hK bp hbpI)
    have h2 := abs_le.mp (hlip bp hbpI a haI)
    have h3 : |bp - a| ≤ u + d := by
      rw [abs_le]; constructor <;> linarith [hha.1, hha.2]
    have h4 : u * |bp - a| ≤ u * (u + d) := mul_le_mul_of_nonneg_left h3 hu0
    have h5 : v + u ^ 2 ≤ d * (1 - u) := by nlinarith
    nlinarith [h1.1, h2.1]
  have hne : S.Nonempty := ⟨bp, hbpS⟩
  have hlev : levelInv K η a = sInf S := by
    unfold levelInv; rw [← hS]; simp [hne]
  rw [hlev]
  constructor
  · refine le_csInf hne fun b hb => ?_
    obtain ⟨hbI, hab⟩ := hb
    by_contra hlt
    push_neg at hlt
    set δ := a - h a - b with hδ
    have hδd : d < δ := by linarith
    have h1 := abs_le.mp (hK b hbI)
    have h2 := abs_le.mp (hlip b hbI a haI)
    have h3 : |b - a| ≤ u + δ := by
      rw [abs_le]; constructor <;> linarith [hha.1, hha.2]
    have h4 : u * |b - a| ≤ u * (u + δ) := mul_le_mul_of_nonneg_left h3 hu0
    have h5 : v + u ^ 2 ≤ d * (1 - u) := by nlinarith
    have h6 : d * (1 - u) < δ * (1 - u) := mul_lt_mul_of_pos_right hδd (by linarith)
    nlinarith [h1.2, h2.2]
  · exact csInf_le ⟨η / 2, fun b hb => hb.1.1⟩ hbpS

/-! ## §8.13 Step 2: the calibration map from the inner experiment -/

/-- Step 2. Conditional on the parent `x`, at level `b`: if the inner quantile has the (W5)
form `t − h(w)` up to `ρ(w) ≤ w₁(w) + w₂(w)` off `bad`, and the moved inner experiment
`P_W{M⁺(x*) + h ≤ t}` equals `α` up to `e` ((8.12.1), with `α = b + c_x(b)`), then
`K_x(b)` equals `α` up to `e` plus the exceptional and crossing probabilities. -/
theorem calib_expansion [NeZero p] (ν : ProbabilityMeasure ℝ) (x : Rows n p) {b t α e : ℝ}
    (h ρ w₁ w₂ : Vec n → ℝ) (bad : Set (Vec n))
    (w5 : ∀ w ∉ bad, |quantile (fitCDF ν (resample x w)) b - (t - h w)| ≤ ρ w)
    (hρ : ∀ w ∉ bad, ρ w ≤ w₁ w + w₂ w)
    (moved : |(sample ν n).real {w | score (resample x w) + h w ≤ t} - α| ≤ e) :
    |calib ν x b - α| ≤ e + (sample ν n).real bad +
      (sample ν n).real {w | |score (resample x w) + h w - t| ≤ 2 * w₁ w} +
      (sample ν n).real {w | |score (resample x w) + h w - t| ≤ 2 * w₂ w} := by
  have key := crossing_transfer (sample ν n) (fun w => score (resample x w) + h w)
    (fun w => quantile (fitCDF ν (resample x w)) b + h w) w₁ w₂ bad (s := t)
    (fun w hw => by
      have := w5 w hw
      have e1 : quantile (fitCDF ν (resample x w)) b + h w - t =
          quantile (fitCDF ν (resample x w)) b - (t - h w) := by ring
      rw [e1]; exact this.trans (hρ w hw))
    moved
  have hset : {w : Vec n | score (resample x w) + h w ≤ quantile (fitCDF ν (resample x w)) b + h w}
      = {w | score (resample x w) ≤ quantile (fitCDF ν (resample x w)) b} := by
    ext w; simp only [Set.mem_setOf_eq, add_le_add_iff_right]
  simp only [hset] at key
  exact key

/-! ## §8.13 Step 3: the outer decision at a data-dependent level -/

/-- Step 3 at one bracketing level `β(x)`. If off `bad` the outer quantile at `β(x)` has the
(W5) form `s − H(x)` up to `ρ(x) ≤ w₁(x) + w₂(x)`, and the moved outer experiment
`P{Mₙ + H ≤ s}` equals `a` up to `e` ((W7), after the cancellation of the signed term), then
the decision at `β(x)` has probability `a` up to `e` plus exceptional and crossing costs. -/
theorem final_level_transfer [NeZero p] (P : ProbabilityMeasure (Vec p))
    (ν : ProbabilityMeasure ℝ) (β : Rows n p → ℝ) {s a e : ℝ}
    (H ρ w₁ w₂ : Rows n p → ℝ) (bad : Set (Rows n p))
    (w5 : ∀ x ∉ bad, |quantile (fitCDF ν x) (β x) - (s - H x)| ≤ ρ x)
    (hρ : ∀ x ∉ bad, ρ x ≤ w₁ x + w₂ x)
    (moved : |(sample P n).real {x | score x + H x ≤ s} - a| ≤ e) :
    |(sample P n).real {x | score x ≤ quantile (fitCDF ν x) (β x)} - a| ≤ e +
      (sample P n).real bad + (sample P n).real {x | |score x + H x - s| ≤ 2 * w₁ x} +
      (sample P n).real {x | |score x + H x - s| ≤ 2 * w₂ x} := by
  have key := crossing_transfer (sample P n) (fun x => score x + H x)
    (fun x => quantile (fitCDF ν x) (β x) + H x) w₁ w₂ bad (s := s)
    (fun x hx => by
      have := w5 x hx
      have e1 : quantile (fitCDF ν x) (β x) + H x - s = quantile (fitCDF ν x) (β x) - (s - H x) := by
        ring
      rw [e1]; exact this.trans (hρ x hx))
    moved
  have hset : {x : Rows n p | score x + H x ≤ quantile (fitCDF ν x) (β x) + H x}
      = {x | score x ≤ quantile (fitCDF ν x) (β x)} := by
    ext x; simp only [Set.mem_setOf_eq, add_le_add_iff_right]
  simp only [hset] at key
  exact key

/-! ## The signed inputs and the sandwich -/

/-- Data for one bracketing level in Step 3 (outer sample). -/
structure OuterLevelData (P : ProbabilityMeasure (Vec p)) [NeZero p] (ν : ProbabilityMeasure ℝ)
    (β : Rows n p → ℝ) (a e : ℝ) where
  s : ℝ
  H : Rows n p → ℝ
  ρ : Rows n p → ℝ
  w₁ : Rows n p → ℝ
  w₂ : Rows n p → ℝ
  bad : Set (Rows n p)
  /-- (W5) at the outer level: output of `w5_quantile` from Lemma 8.11.2 at level `β(x)`. -/
  outer_rank : ∀ x ∉ bad, |quantile (fitCDF ν x) (β x) - (s - H x)| ≤ ρ x
  width : ∀ x ∉ bad, ρ x ≤ w₁ x + w₂ x
  /-- (W7) for the moved outer experiment, after the signed coefficient cancels. -/
  outer_moved : |(sample P n).real {x | score x + H x ≤ s} - a| ≤ e
  /-- Lemma 8.11.3 / Lemmas 8.13.1–8.13.4: exceptional and crossing costs. -/
  crossing : (sample P n).real bad + (sample P n).real {x | |score x + H x - s| ≤ 2 * w₁ x} +
      (sample P n).real {x | |score x + H x - s| ≤ 2 * w₂ x} ≤ e

/-- Data for the inner experiment at parent `x` and level `b` (Step 2). -/
structure InnerLevelData [NeZero p] (ν : ProbabilityMeasure ℝ) (x : Rows n p) (b α v : ℝ) where
  t : ℝ
  h : Vec n → ℝ
  ρ : Vec n → ℝ
  w₁ : Vec n → ℝ
  w₂ : Vec n → ℝ
  bad : Set (Vec n)
  e : ℝ
  /-- (W5) at the inner level (Lemma 8.11.2 conditionally on the outer array). -/
  inner_rank : ∀ w ∉ bad, |quantile (fitCDF ν (resample x w)) b - (t - h w)| ≤ ρ w
  width : ∀ w ∉ bad, ρ w ≤ w₁ w + w₂ w
  /-- (8.12.1): the moved inner experiment has probability `α = b + c_x(b)` up to `e`. -/
  inner_moved : |(sample ν n).real {w | score (resample x w) + h w ≤ t} - α| ≤ e
  /-- Step 2 crossing and exceptional costs, bounded by the parent width `v`. -/
  crossing : e + (sample ν n).real bad +
      (sample ν n).real {w | |score (resample x w) + h w - t| ≤ 2 * w₁ w} +
      (sample ν n).real {w | |score (resample x w) + h w - t| ≤ 2 * w₂ w} ≤ v

/-- The analytic inputs of §§8.11–8.13 at a fixed level `a`, in the form left after this file:
signed shift `c_x` of the calibration map with sup-norm and Lipschitz constant `u_x`, parent
width `v_x`, a gate `G`, inner data at every level (Step 2) and outer data at the two bracketing
levels (Step 3). -/
structure SignedInputs [NeZero p] (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ)
    (η a r Cg Cc : ℝ) where
  G : Set (Rows n p)
  c : Rows n p → ℝ → ℝ
  u : Rows n p → ℝ
  v : Rows n p → ℝ
  u_nonneg : ∀ x ∈ G, 0 ≤ u x
  u_le : ∀ x ∈ G, u x ≤ 1 / 4
  v_nonneg : ∀ x ∈ G, 0 ≤ v x
  gate : ∀ x ∈ G, u x + 2 * (v x + u x ^ 2) ≤ η / 2
  c_bdd : ∀ x ∈ G, ∀ b ∈ Set.Icc (η / 2) (1 - η / 2), |c x b| ≤ u x
  c_lip : ∀ x ∈ G, ∀ b ∈ Set.Icc (η / 2) (1 - η / 2), ∀ b' ∈ Set.Icc (η / 2) (1 - η / 2),
    |c x b - c x b'| ≤ u x * |b - b'|
  inner : ∀ x ∈ G, ∀ b ∈ Set.Icc (η / 2) (1 - η / 2), InnerLevelData ν x b (b + c x b) (v x)
  gate_fail : (sample P n).real Gᶜ ≤ Cg * r
  upper : OuterLevelData P ν (fun x => a - c x a + 2 * (v x + u x ^ 2)) a (Cc * r)
  lower : OuterLevelData P ν (fun x => a - c x a - 2 * (v x + u x ^ 2)) a (Cc * r)

/-- Steps 2 and 3 combined: from the signed inputs, `|e₂⁺(a)| ≤ (Cg + 2 Cc) r`. -/
theorem abs_e2_le_of_signedInputs [NeZero p] {P : ProbabilityMeasure (Vec p)}
    {ν : ProbabilityMeasure ℝ} {η a r Cg Cc : ℝ} (hη : 0 < η) (ha : a ∈ Set.Icc η (1 - η))
    (I : SignedInputs (n := n) P ν η a r Cg Cc) :
    |doubleCoverage (n := n) P ν η a - a| ≤ (Cg + 2 * Cc) * r := by
  -- Step 2: the calibration-map expansion on the gate
  have expand : ∀ x ∈ I.G, ∀ b ∈ Set.Icc (η / 2) (1 - η / 2), |calib ν x b - b - I.c x b| ≤ I.v x := by
    intro x hx b hb
    let D := I.inner x hx b hb
    have := calib_expansion ν x D.h D.ρ D.w₁ D.w₂ D.bad D.inner_rank D.width D.inner_moved
    have e1 : calib ν x b - b - I.c x b = calib ν x b - (b + I.c x b) := by ring
    rw [e1]; exact this.trans D.crossing
  -- Lemma 8.1.8 on the gate
  have key : ∀ x ∈ I.G,
      η / 2 ≤ a - I.c x a - 2 * (I.v x + I.u x ^ 2) ∧
      a - I.c x a - 2 * (I.v x + I.u x ^ 2) ≤ calibLevel ν η x a ∧
      calibLevel ν η x a ≤ a - I.c x a + 2 * (I.v x + I.u x ^ 2) ∧
      a - I.c x a + 2 * (I.v x + I.u x ^ 2) ≤ 1 - η / 2 := by
    intro x hx
    have hu0 := I.u_nonneg x hx
    have hv0 := I.v_nonneg x hx
    have hsm := I.gate x hx
    have haI : a ∈ Set.Icc (η / 2) (1 - η / 2) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hha := abs_le.mp (I.c_bdd x hx a haI)
    obtain ⟨l, r'⟩ := levelInv_bracket (calib ν x) (I.c x) ha hu0 (I.u_le x hx) hv0 hsm
      (expand x hx) (I.c_bdd x hx) (I.c_lip x hx)
    exact ⟨by linarith [ha.1, hha.2], l, r', by linarith [ha.2, hha.1]⟩
  -- Step 3 at the two bracketing levels
  have up := final_level_transfer P ν _ I.upper.H I.upper.ρ I.upper.w₁ I.upper.w₂ I.upper.bad
    I.upper.outer_rank I.upper.width I.upper.outer_moved
  have lo := final_level_transfer P ν _ I.lower.H I.lower.ρ I.lower.w₁ I.lower.w₂ I.lower.bad
    I.lower.outer_rank I.lower.width I.lower.outer_moved
  have cu := I.upper.crossing
  have cl := I.lower.crossing
  -- the sandwich
  set A := {x : Rows n p | score x ≤ quantile (fitCDF ν x) (calibLevel ν η x a)}
  set Up := {x : Rows n p | score x ≤
    quantile (fitCDF ν x) (a - I.c x a + 2 * (I.v x + I.u x ^ 2))}
  set Lo := {x : Rows n p | score x ≤
    quantile (fitCDF ν x) (a - I.c x a - 2 * (I.v x + I.u x ^ 2))}
  have hAUp : A ⊆ Up ∪ I.Gᶜ := by
    intro x hxA
    by_cases hx : x ∈ I.G
    · left
      obtain ⟨k1, k2, k3, k4⟩ := key x hx
      exact le_trans hxA (quantile_fitCDF_mono ν x (by linarith) k3 (by linarith))
    · right; exact hx
  have hLoA : Lo ⊆ A ∪ I.Gᶜ := by
    intro x hxL
    by_cases hx : x ∈ I.G
    · left
      obtain ⟨k1, k2, k3, k4⟩ := key x hx
      exact le_trans hxL (quantile_fitCDF_mono ν x (by linarith) k2 (by linarith))
    · right; exact hx
  have h1 : (sample P n).real A ≤ (sample P n).real Up + (sample P n).real I.Gᶜ :=
    (measureReal_mono hAUp).trans (measureReal_union_le _ _)
  have h2 : (sample P n).real Lo ≤ (sample P n).real A + (sample P n).real I.Gᶜ :=
    (measureReal_mono hLoA).trans (measureReal_union_le _ _)
  have hg := I.gate_fail
  have hg0 : 0 ≤ (sample P n).real I.Gᶜ := measureReal_nonneg
  have up' := abs_le.mp up
  have lo' := abs_le.mp lo
  have he : doubleCoverage (n := n) P ν η a = (sample P n).real A := rfl
  rw [he, abs_le]
  constructor <;> linarith

/-- The assumption left after this file: uniform signed inputs at scale `r = D²/n`. -/
def SignedInputsHold (β M κ K B η Cstar bC ρ : ℝ) : Prop :=
  ∃ Cg Cc : ℝ, ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
    (ν : ProbabilityMeasure ℝ), dataClass P M κ K → ProjCramer P Cstar bC ρ n →
    skewWeightClass ν B → (p : ℝ) ≤ exp ((n : ℝ) ^ β) →
    ∀ a ∈ Set.Icc η (1 - η), Nonempty (SignedInputs (n := n) P ν η a (rate2 n p) Cg Cc)

/-- **Theorem 4.2** from the signed inputs of §§8.11 and 8.13. -/
theorem theorem_4_2_of_signedInputs {β M κ K B η Cstar bC ρ : ℝ} (hη : 0 < η)
    (hI : SignedInputsHold β M κ K B η Cstar bC ρ) :
    DoubleCoverageClaim β M κ K B η Cstar bC ρ := by
  obtain ⟨Cg, Cc, hI⟩ := hI
  refine ⟨Cg + 2 * Cc, fun n p _ _ P ν hP hC hν hp a ha => ?_⟩
  exact abs_e2_le_of_signedInputs hη ha (hI n p P ν hP hC hν hp a ha).some

end DoubleWild
end OrdinaryWildThreeHalves
