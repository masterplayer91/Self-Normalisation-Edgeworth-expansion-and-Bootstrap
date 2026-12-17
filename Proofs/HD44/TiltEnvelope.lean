import HD44.FiniteLaplace
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq likelihood translated_mass)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Tilt
variable {m : ℕ}

abbrev N := gaussianReal 0 1
abbrev Space (m : ℕ) := ℝ × ℝ × Vec m
abbrev law (m : ℕ) := N.prod (N.prod (freq m))
abbrev Terms (m : ℕ) := (Fin m × Fin 3) ⊕ (Fin 3 × Fin 3)

theorem gauss_int : Integrable (fun z : ℝ => exp (z^2/4)) N := by
  unfold N
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Eventually.of_forall fun _ => lt_top_iff_ne_top.mpr gaussianPDF_ne_top)]
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹).congr (Eventually.of_forall fun x => ?_)
  simp only [toReal_gaussianPDF, smul_eq_mul]
  simp [gaussianPDFReal, mul_assoc, ← Real.exp_add]
  ring_nf
  simp

theorem prod_int (m : ℕ) : Integrable (fun z => exp (dot z z /4)) (freq m) := by
  letI : MeasureSpace ℝ := ⟨N⟩
  letI : SigmaFinite (volume : Measure ℝ) := inferInstanceAs (SigmaFinite N)
  have h := Integrable.fintype_prod (ι := Fin m) (E := ℝ)
    (f := fun _ z => exp (z^2/4)) (fun _ => gauss_int)
  change Integrable (fun z : Vec m => ∏ i, exp (z i ^ 2 / 4)) (freq m) at h
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only [dot, sum_div, sq, Real.exp_sum]

def weight (r : Fin 3) (z : Space m) : ℝ :=
  ![1,z.1,z.2.1] r

def feature : Terms m → Space m → ℝ
  | .inl (j,i), z => z.2.2 j * weight i z
  | .inr (i,j), z => weight i z * weight j z

def energy (z : Space m) := 1 + z.1^2 + z.2.1^2 + dot z.2.2 z.2.2

theorem energy_int (m : ℕ) : Integrable (fun z => exp (energy z /4)) (law m) := by
  refine ((gauss_int.mul_prod (gauss_int.mul_prod (prod_int m))).const_mul
    (exp (1/4))).congr (Eventually.of_forall fun z => ?_)
  simp only [energy, ← exp_add]
  ring_nf

theorem dot_pos (z : Vec m) : 0 ≤ dot z z := sum_nonneg fun _ _ => mul_self_nonneg _

theorem weight_sq (r : Fin 3) (z : Space m) : weight r z ^ 2 ≤ energy z := by
  unfold energy
  have d := dot_pos z.2.2
  fin_cases r <;> simp [weight] <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2.1]

lemma mul_le_energy {x y h : ℝ} (hx : x^2 ≤ h) (hy : y^2 ≤ h) : |x*y| ≤ h := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x+y), sq_nonneg (x-y)]

theorem envelope (m : ℕ) : Laplace.Envelope (law m) feature energy := by
  have mw (i : Fin 3) : Measurable (weight (m := m) i) := by
    unfold weight
    fin_cases i <;> simp <;> fun_prop
  refine ⟨?_, fun z => (sq_nonneg _).trans (weight_sq 0 z), ?_, energy_int m⟩
  · rintro (⟨j,i⟩|⟨i,j⟩)
    · exact ((measurable_pi_apply j).comp measurable_snd.snd).mul (mw i)
    · exact (mw i).mul (mw j)
  · rintro (⟨j,i⟩|⟨i,j⟩) z
    · apply mul_le_energy _ (weight_sq i z)
      have sub : z.2.2 j * z.2.2 j ≤ dot z.2.2 z.2.2 :=
        single_le_sum (f := fun k => z.2.2 k * z.2.2 k)
          (fun _ _ => mul_self_nonneg _) (mem_univ j)
      unfold energy
      nlinarith [sq_nonneg z.1, sq_nonneg z.2.1]
    · exact mul_le_energy (weight_sq i z) (weight_sq j z)

end Tilt

end HD44.Six.Counts.SparseRank
