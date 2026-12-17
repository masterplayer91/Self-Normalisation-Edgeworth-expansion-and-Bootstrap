import HD44.PopulationScale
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

open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair
variable {n p : ℕ} {D : Rows m p} {I J : Finset (Fin p)}
variable {l l₀ a b c x y : Vec p}

variable {P : RowLaw p} {M : ℝ} {w : Fin p → ℝ}

def major6 (w : Fin p → ℝ) (x : Vec p) := ∑ j, w j * (1 + (x j)^6)

lemma major6_moment (mom : Sixth (P : Measure (Vec p)) M) (wn : ∀ j, 0 ≤ w j) :
    Integrable (major6 w) (P : Measure (Vec p)) ∧
    (∫ x, major6 w x ∂(P : Measure (Vec p))) ≤ (1+M) * ∑ j, w j := by
  have hi (j : Fin p) : Integrable (fun x => w j * (1 + x j ^ 6)) (P : Measure (Vec p)) :=
    ((integrable_const (1:ℝ)).add (mom.int6 j)).const_mul (w j)
  refine ⟨integrable_finset_sum _ fun j _ => hi j,?_⟩
  unfold major6
  rw [integral_finset_sum _ (fun j _ => hi j),mul_sum]
  apply sum_le_sum
  intro j _
  rw [integral_const_mul,integral_add (integrable_const _) (mom.int6 j),integral_const]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  rw [mul_comm (1+M)]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mom.mom6 j)) (wn j)

theorem weighted_pair {f : Vec p → ℝ} {g : Params p → ℝ}
    (mom : Sixth (P : Measure (Vec p)) M) (wn : ∀ j, 0 ≤ w j)
    (fi : Integrable f (P : Measure (Vec p)))
    (gi : Integrable g ((P : Measure (Vec p)).prod (P : Measure (Vec p))))
    (point : ∀ x y, |f x + f y + g (x,y)| ≤ major6 w x + major6 w y) :
    |(∫ x, f x ∂(P : Measure (Vec p))) + (1/2:ℝ) *
      (∫ z, g z ∂((P : Measure (Vec p)).prod (P : Measure (Vec p))))| ≤
      (1+M) * ∑ j,w j := by
  let μ := (P : Measure (Vec p))
  have lc {a : Vec p → ℝ} (i : Integrable a μ) :
      Integrable (fun z => a z.1) (μ.prod μ) := by
    simpa using i.mul_prod (integrable_const (μ := μ) (1:ℝ))
  have rc {a : Vec p → ℝ} (i : Integrable a μ) :
      Integrable (fun z => a z.2) (μ.prod μ) := by
    simpa using (integrable_const (μ := μ) (1:ℝ)).mul_prod i
  obtain ⟨mi,mb⟩ := major6_moment mom wn
  have pair : Integrable (fun z => f z.1 + f z.2) (μ.prod μ) := (lc fi).add (rc fi)
  have e := (abs_integral_le_integral_abs (μ := μ.prod μ)
    (f := fun z => f z.1 + f z.2 + g z)).trans
    (integral_mono (pair.add gi).abs ((lc mi).add (rc mi)) (fun z => point z.1 z.2))
  simp only [Pi.add_apply] at e
  rw [integral_add pair gi,integral_add (lc fi) (rc fi),integral_add (lc mi) (rc mi),
    integral_fun_fst,integral_fun_snd,integral_fun_fst,integral_fun_snd] at e
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,μ] at e
  rw [abs_le]
  obtain ⟨l,u⟩ := abs_le.mp e
  constructor <;> linarith only [l,u,mb]

end Tilt

end HD44.Six.Counts.SparseRank
