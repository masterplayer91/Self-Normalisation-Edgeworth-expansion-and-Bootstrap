/-
  §8.11, Lemma 8.11.2, "It remains to remove the noise", for signed smoothed densities.
  Via Debraj's Section 2 lemma `SelfNormalized.AuditRevision.signed_noise_transfer` ((F1) core):
  * `smooth_set_eq`: `∫_S smDens μ g X v = ∫ g(x) γ_k{y : X(x) + √v y ∈ S} dμ(x)`;
  * `gauss_coord_tail`: `γ_k{y : d < |√v y_j|} ≤ v/d²`;
  * `noise_removal`: for `g ∈ L²(μ)`,
    `|∫_{X ∈ O} g dμ - ∫_O smDens μ g X v| ≤ ‖g‖₂ (√(Σⱼ μ{|X_j - t_j| ≤ d}) + k v/d²)`.
-/
import SelfNormalized.Section811BandColumns
import SelfNormalized.SectionTwoCore

open MeasureTheory Real Finset ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

open SelfNormalized.GaussianOrthant in
theorem orthant_measurable {k : ℕ} (t : Fin k → ℝ) : MeasurableSet (orthant t) := by
  simp only [orthant, Set.setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)

section
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}

theorem smooth_set_eq (μ : Measure Ω) [SFinite μ] (g : Ω → ℝ) (hg : Measurable g)
    (hgi : Integrable g μ) (X : Ω → Fin k → ℝ) (hX : Measurable X) {v : ℝ≥0} (hv : v ≠ 0)
    {S : Set (Fin k → ℝ)} (hS : MeasurableSet S) :
    ∫ y in S, smDens μ g X v y =
      ∫ x, g x * (Measure.pi fun _ : Fin k => gaussianReal 0 1).real
        {y | X x + Real.sqrt v • y ∈ S} ∂μ := by
  rw [smDens_setIntegral μ g hg hgi X hX hv hS]
  congr 1; funext x; congr 1
  have h := pi_gaussian_shift (X x) (Real.sqrt v)
  have hvv : (⟨Real.sqrt v ^ 2, sq_nonneg _⟩ : ℝ≥0) = v := by
    ext; simp [Real.sq_sqrt v.2]
  rw [hvv] at h
  rw [← h, map_measureReal_apply (by fun_prop) hS]
  rfl

theorem gauss_sq_integral : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := gauss_exp_moment 2 (by norm_num) 0
  simp [gaussP] at h
  have h' : ((∫ x, x ^ 2 ∂(gaussianReal 0 1) : ℝ) : ℂ) = ∫ x, (x : ℂ) ^ 2 ∂(gaussianReal 0 1) := by
    rw [← integral_complex_ofReal]; push_cast; rfl
  exact_mod_cast h'.trans h

theorem gauss_tail_cheb {v : ℝ≥0} {d : ℝ} (hd : 0 < d) :
    (gaussianReal 0 1).real {x | d < |Real.sqrt v * x|} ≤ v / d ^ 2 := by
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    have := (gauss_pow_exp_integrable 2 0).norm
    refine this.congr (ae_of_all _ fun x => ?_)
    simp [Complex.norm_real, sq_abs]
  have hsub : {x : ℝ | d < |Real.sqrt v * x|} ⊆ {x | d ^ 2 ≤ v * x ^ 2} := fun x hx => by
    simp only [Set.mem_setOf_eq] at hx ⊢
    have h1 : d ^ 2 ≤ |Real.sqrt v * x| ^ 2 := pow_le_pow_left₀ hd.le hx.le 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (NNReal.coe_nonneg v)] at h1
    exact h1
  have cheb := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1)
    (ae_of_all _ fun x => by positivity) (hsq.const_mul (v : ℝ)) (d ^ 2)
  rw [integral_const_mul, gauss_sq_integral, mul_one] at cheb
  have hpos : 0 < d ^ 2 := by positivity
  calc (gaussianReal 0 1).real {x | d < |Real.sqrt v * x|}
      ≤ (gaussianReal 0 1).real {x | d ^ 2 ≤ v * x ^ 2} :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ v / d ^ 2 := by rw [le_div_iff₀ hpos]; linarith

theorem pi_coord_tail {v : ℝ≥0} {d : ℝ} (hd : 0 < d) (j : Fin k) :
    (Measure.pi fun _ : Fin k => gaussianReal 0 1).real {y | d < |Real.sqrt v * y j|} ≤
      v / d ^ 2 := by
  classical
  have e : {y : Fin k → ℝ | d < |Real.sqrt v * y j|} =
      Set.univ.pi fun l => if l = j then {x : ℝ | d < |Real.sqrt v * x|} else Set.univ := by
    ext y; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h l; split_ifs with hl
      · subst hl; exact h
      · trivial
    · intro h; simpa using h j
  rw [e, measureReal_def, Measure.pi_pi]
  have : ∏ l, (gaussianReal 0 1) (if l = j then {x : ℝ | d < |Real.sqrt v * x|} else Set.univ) =
      (gaussianReal 0 1) {x : ℝ | d < |Real.sqrt v * x|} := by
    rw [Finset.prod_eq_single j (fun l _ hl => by rw [if_neg hl, measure_univ])
      (fun h => absurd (Finset.mem_univ j) h), if_pos rfl]
  rw [this]
  exact gauss_tail_cheb hd

open SelfNormalized.GaussianOrthant in
/-- **Noise removal for a signed smoothed density.** -/
theorem noise_removal (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → ℝ) (hg : Measurable g)
    (hg2 : MemLp g 2 μ) (X : Ω → Fin k → ℝ) (hX : Measurable X) {v : ℝ≥0} (hv : v ≠ 0)
    (t : Fin k → ℝ) {d : ℝ} (hd : 0 < d) :
    |(∫ x in X ⁻¹' orthant t, g x ∂μ) - ∫ y in orthant t, smDens μ g X v y| ≤
      Real.sqrt (∫ x, g x ^ 2 ∂μ) *
        (Real.sqrt (∑ j, μ.real {x | |X x j - t j| ≤ d}) + k * (v / d ^ 2)) := by
  set N := Measure.pi fun _ : Fin k => gaussianReal 0 1
  have hgi : Integrable g μ := hg2.integrable (by norm_num)
  rw [smooth_set_eq μ g hg hgi X hX hv (orthant_measurable t)]
  set A := X ⁻¹' orthant t
  set S := ⋃ j, {x | |X x j - t j| ≤ d}
  set D := {y : Fin k → ℝ | ∃ j, d < |Real.sqrt v * y j|}
  set Bs := {p : Ω × (Fin k → ℝ) | X p.1 + Real.sqrt v • p.2 ∈ orthant t}
  have hXj : ∀ j, Measurable fun x => X x j := fun j => (measurable_pi_apply j).comp hX
  have hA : MeasurableSet A := hX (orthant_measurable t)
  have hS : MeasurableSet S := MeasurableSet.iUnion fun j =>
    measurableSet_le (((hXj j).sub_const _).abs) measurable_const
  have hB : MeasurableSet Bs := by
    have : Measurable fun p : Ω × (Fin k → ℝ) => X p.1 + Real.sqrt v • p.2 :=
      (hX.comp measurable_fst).add (measurable_snd.const_smul (Real.sqrt v))
    exact this (orthant_measurable t)
  have agree : ∀ x ∉ S, ∀ y ∉ D, (x ∈ A ↔ (x, y) ∈ Bs) := by
    intro x hx y hy
    simp only [S, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_le] at hx
    simp only [D, Set.mem_setOf_eq, not_exists, not_lt] at hy
    simp only [A, Bs, Set.mem_preimage, Set.mem_setOf_eq, orthant, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    refine forall_congr' fun j => ?_
    have h1 := hx j
    have h2 := abs_le.mp (hy j)
    rcases lt_abs.mp h1 with h | h
    · constructor <;> intro _ <;> linarith
    · constructor <;> intro hh <;> linarith
  have base := SelfNormalized.AuditRevision.signed_noise_transfer μ N g hg2 A S D Bs hA hS hB agree
  have eslice : ∀ x, N.real ((fun y => (x, y)) ⁻¹' Bs) =
      N.real {y | X x + Real.sqrt v • y ∈ orthant t} := fun x => rfl
  simp_rw [eslice] at base
  refine base.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.sqrt_nonneg _))
  · exact Real.sqrt_le_sqrt (measureReal_iUnion_fintype_le _)
  · have hD : D = ⋃ j, {y : Fin k → ℝ | d < |Real.sqrt v * y j|} := by
      ext y; simp [D]
    rw [hD]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ j, N.real {y : Fin k → ℝ | d < |Real.sqrt v * y j|} ≤ ∑ _j : Fin k, (v : ℝ) / d ^ 2 :=
          Finset.sum_le_sum fun j _ => pi_coord_tail hd j
      _ = k * (v / d ^ 2) := by simp

end

end Section811
end OrdinaryWildThreeHalves
