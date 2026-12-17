import HD44.XHCauchy
import HD44.GradeRow
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace High
variable {E Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℂ}
variable {A B C H R U X Y L : ℝ} {n p : ℕ}

variable {G : ι → Ω → ℂ} {P : (ι → ℂ) → ℂ}

theorem extract (hf : Bdd f) (hg : ∀ i, Bdd (G i)) (dp : ContDiff ℂ ∞ P)
    (rp : 0 < R) (up : 0 < U)
    (h : ∀ z : ι → ℂ, (∀ j, ‖z j‖ ≤ R) →
      ‖(∫ x,f x * Complex.exp (∑ j,z j*G j x) ∂μ) - P z‖ ≤ B)
    (k : ∀ z : ι → ℂ, (∀ j, ‖z j‖ ≤ U) → ‖P z‖ ≤ C) :
    ‖∫ x,f x * (∏ j,G j x) ∂μ‖ ≤ B/R^Fintype.card ι + C/U^Fintype.card ι := by
  have e (z : ι → ℂ) : ∑ i,z i • unitVec i = z := by
    ext j
    rw [Finset.sum_apply]
    simp [unitVec,Pi.single_apply,ite_mul,mul_ite]
  simpa only [card_univ] using extract_aux hf hg dp rp up univ
    (by simpa only [e] using h) (by simpa only [e] using k)

def mark (G : ι → Ω → ℂ) (z : ι → ℂ) (x : Ω) := ∑ j,z j*G j x

theorem mark_bdd (hg : ∀ i,Bdd (G i)) (z : ι → ℂ) : Bdd (mark G z) :=
  Bdd.sum (h:=fun j x => z j*G j x) (fun i => (Bdd.const _).mul (hg i)) _

theorem bdd_pow (hf : Bdd f) (m : ℕ) : Bdd (fun x => f x^m) := by
  induction m with
  | zero => simpa using (Bdd.const (Ω:=Ω) 1)
  | succ m ih => simp only [pow_succ]; exact ih.mul hf

def first (μ : Measure Ω) (f : Ω → ℂ) (G : ι → Ω → ℂ) (z : ι → ℂ) :=
  ∫ x, f x * mark G z x ∂μ

def second (μ : Measure Ω) (f : Ω → ℂ) (G : ι → Ω → ℂ) (z : ι → ℂ) :=
  (∫ x, f x * mark G z x ^ 2 ∂μ) / 2

theorem first_id (μ : Measure Ω) [IsFiniteMeasure μ] (hf : Bdd f) (hg : ∀ i, Bdd (G i))
    (z : ι → ℂ) :
    first μ f G z = ∑ i,z i * ∫ x,f x * G i x ∂μ := by
  have eq (x : Ω) : f x * mark G z x = ∑ i,z i*(f x*G i x) := by
    rw [mark,mul_sum]; exact sum_congr rfl fun i _ => by ring
  unfold first
  simp_rw [eq]
  rw [integral_finset_sum univ (fun i _ => ((hf.mul (hg i)).int μ).const_mul (z i))]
  simp only [integral_const_mul]

theorem second_id (μ : Measure Ω) [IsFiniteMeasure μ] (hf : Bdd f) (hg : ∀ i, Bdd (G i))
    (z : ι → ℂ) :
    second μ f G z =
      (∑ i,∑ j,z i * z j * ∫ x, f x * G i x * G j x ∂μ) / 2 := by
  have eq (x : Ω) : f x * mark G z x ^ 2 =
      ∑ i,∑ j,z i*z j*(f x*G i x*G j x) := by
    simp only [mark,sq,sum_mul,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h (i j) := (((hf.mul (hg i)).mul (hg j)).int μ).const_mul (z i*z j)
  unfold second
  simp_rw [eq]
  rw [integral_finset_sum univ (fun i _ => integrable_finset_sum univ (fun j _ => h i j))]
  simp_rw [fun i => integral_finset_sum univ (fun j _ => h i j),integral_const_mul]

def quad (μ : Measure Ω) (f : Ω → ℂ) (G : ι → Ω → ℂ) (z : ι → ℂ) :=
  (∫ x,f x ∂μ) + first μ f G z + second μ f G z

theorem quad_smooth (μ : Measure Ω) [IsFiniteMeasure μ] (hf : Bdd f) (hg : ∀ i,Bdd (G i)) :
    ContDiff ℂ ∞ (quad μ f G) := by
  unfold quad
  simp_rw [first_id μ hf hg,second_id μ hf hg]
  exact (contDiff_const.add (ContDiff.sum fun i _ => (contDiff_apply ℂ ℂ i).mul contDiff_const)).add
    ((ContDiff.sum fun i _ => ContDiff.sum fun j _ => ((contDiff_apply ℂ ℂ i).mul
      (contDiff_apply ℂ ℂ j)).mul contDiff_const).div_const _)

theorem quad_smul (μ : Measure Ω) [IsFiniteMeasure μ] (hf : Bdd f) (hg : ∀ i,Bdd (G i))
    (t : ℂ) (z : ι → ℂ) :
    quad μ f G (t • z) = (∫ x,f x ∂μ) + t * first μ f G z + t^2 * second μ f G z := by
  simp only [quad,first_id μ hf hg,second_id μ hf hg,Pi.smul_apply,smul_eq_mul]
  simp_rw [←mul_div_assoc,mul_sum]
  congr 2
  · exact sum_congr rfl fun i _ => by ring
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end High
end HD44.Six.Counts.SparseRank.Pop
