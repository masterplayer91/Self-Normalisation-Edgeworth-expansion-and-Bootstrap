import SelfNormalized.Section826GramSmooth
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (liftIndices)
set_option maxHeartbeats 1200000
variable {n p : ℕ}

open scoped ContDiff
open SelfNormalized.CubeDensityChart
open SelfNormalized.EmpiricalGaussian (spectrum)
open SelfNormalized.EmpiricalCube (uniform_local_tangent)

variable {v κ K η B b : ℝ}

def widthModel (y : Rows n p) (b : ℝ) : Model p :=
  ((fun i j => rankFactor (sampleScatter y) i j), scatterEntry y, b)

theorem sampleScatter_norm (y : Rows n p) (bn : 0 ≤ B)
    (ub : ∀ i, sampleScatter y i i ≤ B) : ‖scatterEntry y‖ ≤ B := by
  apply (pi_norm_le_iff_of_nonneg bn).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg bn).mpr
  intro j
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have q := add_le_add (ub i) (ub j)
  change ∑ k, y k i * y k i + ∑ k, y k j * y k j ≤ B + B at q
  rw [← Finset.sum_add_distrib] at q
  have step : (∑ k, (|y k i * y k j| + |y k i * y k j|)) ≤ B + B := by
    refine le_trans (Finset.sum_le_sum ?_) q
    intro k _
    rw [abs_mul]
    nlinarith only [sq_nonneg (|y k i|-|y k j|), sq_abs (y k i), sq_abs (y k j)]
  rw [Finset.sum_add_distrib] at step
  linarith only [step]

theorem widthModel_mem (y : Rows n p) (vp : 0 < v) (ep : 0 < η) (bn : 0 ≤ B)
    (hb : b ∈ Icc η (1-η)) (diag : ∀ i, sampleScatter y i i ∈ Icc v B)
    (sp : spectrum (scaleScatter (sampleScatter y)) κ K) :
    widthModel y b ∈ scatterClass p v κ K η (max 1 B) := by
  let A := rankFactor (sampleScatter y)
  have pos i : 0 < sampleScatter y i i := vp.trans_le (diag i).1
  have eq := sample_rankFactor_gram y pos
  have an : ‖(fun i j => A i j)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    have sum : ∑ k, A i k ^ 2 = 1 := by
      simpa only [A, sq, Matrix.mul_apply, Matrix.transpose_apply] using rankFactor_diag y i
    have t : A i j ^ 2 ≤ 1 := (Finset.single_le_sum (s:=Finset.univ)
      (f:=fun k => A i k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq sum
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith only [t, sq_nonneg (A i j-1), sq_nonneg (A i j+1)]
  refine ⟨?_,hb.1,hb.2,fun i => (diag i).1,?_,?_⟩
  · have sn := sampleScatter_norm y bn (fun i => (diag i).2)
    have hl : ‖b‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (ep.trans_le hb.1)]
      linarith [hb.2]
    simp only [widthModel, Prod.norm_def]
    exact max_le (an.trans (le_max_left ..))
      (max_le (sn.trans (le_max_right ..)) (hl.trans (le_max_left ..)))
  · intro i j
    change (A * A.transpose) i j * (√(sampleScatter y i i)*√(sampleScatter y j j)) =
      sampleScatter y i j
    exact (eq_div_iff (mul_ne_zero (Real.sqrt_pos.mpr (pos i)).ne'
      (Real.sqrt_pos.mpr (pos j)).ne')).mp (congrArg (fun T => T i j) eq)
  · exact eq.symm ▸ sp

theorem widthChart_model [NeZero p] {r : ℕ} (rp : 1 ≤ r) (j : Fin p)
    (vp : 0 < v) (kp : 0 < κ) (Kp : 0 < K) (ep : 0 < η)
    {s : Model p} (hs : s ∈ scatterClass p v κ K η B) :
    ContDiffAt ℝ r (widthChart j) s.2 := by
  cases p with
  | zero => exact Fin.elim0 j
  | succ p =>
    exact widthChart_smooth j (scatter_witness p r rp vp kp Kp ep hs).1
      (vp.trans_le (hs.2.2.2.1 j))

/-- At all sample sizes, one bound controls every joint derivative through
order d on the prescribed diagonal, spectral and level ranges. -/
theorem uniform_width_derivatives [NeZero p] (d : ℕ) (j : Fin p)
    (vp : 0 < v) (kp : 0 < κ) (Kp : 0 < K) (ep : 0 < η) (bn : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ} (y : Rows m p) (b : ℝ), b ∈ Icc η (1-η) →
      (∀ i, sampleScatter y i i ∈ Icc v B) → spectrum (scaleScatter (sampleScatter y)) κ K →
      widthChart j (scatterEntry y,b) = movingWidth (sampleScatter y) b j ∧
      ∀ l ≤ d, ‖iteratedFDeriv ℝ l (widthChart j) (scatterEntry y,b)‖ ≤ C := by
  let S := scatterClass p v κ K η (max 1 B)
  have cp : IsCompact S := compact_scatter ..
  have bound (l : ℕ) : ∃ C : ℝ, ∀ s ∈ S, ‖iteratedFDeriv ℝ l (widthChart j) s.2‖ ≤ C := by
    apply cp.exists_bound_of_continuousOn
    intro s hs
    have sm := widthChart_model (r:=l+1) (by omega) j vp kp Kp ep hs
    have h := sm.iteratedFDeriv_right (m:=0) (i:=l) (by simp)
    exact (h.continuousAt.comp continuous_snd.continuousAt).continuousWithinAt
  choose C hC using bound
  refine ⟨∑ l ∈ Finset.range (d+1), max (C l) 0, Finset.sum_nonneg (fun _ _ => le_max_right ..), ?_⟩
  intro m y b hb diag sp
  have hs := widthModel_mem y vp ep bn hb diag sp
  refine ⟨(movingWidth_chart y j 1 le_rfl kp Kp (ep.trans_le hb.1)
    (by linarith [hb.2]) (fun i => vp.trans_le (diag i).1) sp).2, ?_⟩
  intro l hl
  exact (hC l _ hs).trans ((le_max_left _ _).trans (Finset.single_le_sum
    (f:=fun k => max (C k) 0) (fun _ _ => le_max_right ..) (Finset.mem_range.mpr (by omega))))

#print axioms uniform_width_derivatives
end SelfNormalized.TwoRunBounds
end
