import HD44.XFScalar
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Osc Osc.Retain
open Uniform.Cubic (On len extendI)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace Annulus
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {b ρ M K κ E G L N A B t u a C q c T R H : ℝ}
variable {I : Finset (Fin p)} {θ z s : Vec p}
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {f g : Ω → ℂ}


lemma ia {r s : Ω → ℝ} (b : Integrable r μ) (h : Integrable s μ) :
    Integrable (fun x => r x + s x) μ := b.add h

def Light (μ : Measure Ω) (r : Ω → ℝ) (C : ℝ) :=
  ∀ t : ℝ, |t| = 2 → (∫ x, exp (t*r x) ∂μ) ≤ 1+C

lemma avg_load {r : Ω → ℝ} (b : BD r) (h : Light μ r C) :
    Integrable (fun x => load (r x)) μ ∧ (∫ x, load (r x) ∂μ) ≤ 2*C := by
  have a := ((BD.const 2).mul b).ex.int μ
  have d := ((BD.const (-2)).mul b).ex.int μ
  simp only [load,← neg_mul]
  refine ⟨(ia a d).sub (integrable_const _),?_⟩
  rw [integral_sub (ia a d) (integrable_const _),integral_add a d,integral_const,
    measureReal_univ_eq_one,one_smul]
  linarith only [h 2 (by norm_num),h (-2) (by norm_num)]

lemma rotate (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ (u*z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1,by simp,by simp [hz]⟩
  have hn := norm_ne_zero_iff.mpr hz
  refine ⟨(starRingEnd ℂ) z / (‖z‖:ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (norm_nonneg _),div_self hn]
  · rw [div_mul_eq_mul_div,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ←Complex.ofReal_div,Complex.ofReal_re,sq,mul_div_cancel_right₀ _ hn]

lemma avg_phase (bf : Bdd f) (bg : Bdd g) (one : ∀ x, ‖f x‖ = 1)
    (br : BD (fun x => (g x).re)) (bi : BD (fun x => (g x).im))
    (hr : Light μ (fun x => (g x).re) C) (hi : Light μ (fun x => (g x).im) C)
    (deficit : A ≤ 1 - ‖∫ x, f x ∂μ‖^2) :
    ‖∫ x, f x * Complex.exp (g x) ∂μ‖ ≤ exp (9*C-A/4) := by
  obtain ⟨w,hw,rw₀⟩ := rotate (∫ x, f x * Complex.exp (g x) ∂μ)
  have a := ((Bdd.const w).mul bf).int μ
  have d := ((Bdd.const w).mul (bf.mul bg.ex)).int μ
  have er := ((BD.const 2).mul br).ex.int μ
  obtain ⟨ir,lr⟩ := avg_load br hr
  obtain ⟨ii,li⟩ := avg_load bi hi
  have bound (x : Ω) :
      2*(w*(f x*Complex.exp (g x))).re ≤ (w*f x).re + exp (2*(g x).re) +
        4*load (g x).re + 4*load (g x).im := by
    rw [←mul_assoc]
    exact phase_bound _ _ (by rw [norm_mul,hw,one,one_mul])
  have h := integral_mono (d.re.const_mul 2)
    ((ia (ia a.re er) (ir.const_mul 4)).add (ii.const_mul 4)) bound
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (ia (ia a.re er) (ir.const_mul 4)) (ii.const_mul 4),
    integral_add (ia a.re er) (ir.const_mul 4),integral_add a.re er,integral_const_mul,
    integral_const_mul,integral_re d,integral_re a,integral_const_mul,integral_const_mul] at h
  change 2*(w*(∫ x, f x * Complex.exp (g x) ∂μ)).re ≤
    (w*(∫ x, f x ∂μ)).re + _ + _ + _ at h
  have rm := Complex.re_le_norm (w * ∫ x, f x ∂μ)
  rw [norm_mul,hw,one_mul] at rm
  have cn : 0 ≤ C := by
    have u := integral_nonneg (μ:=μ) (fun x => (sq_nonneg _).trans_eq (load_sq (g x).re).symm)
    linarith
  refine le_trans ?_ (add_one_le_exp _)
  linarith only [h,lr,li,rw₀,rm,hr 2 (by norm_num),deficit,cn,sq_nonneg (1-‖∫ x, f x ∂μ‖)]

end Annulus
end HD44.Six.Counts.SparseRank.Pop
