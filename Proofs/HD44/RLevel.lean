import HD44.RLevelNormalize
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {j : Fin p}
variable {c q s u C N : ℝ} {L : Fin k → Fin p → Params p}


namespace Level

theorem rescale (np : 0 < N) (a b : ℝ) :
    √(N^2+a^2+b^2) = N * √(1+(N⁻¹*a)*(N⁻¹*a)+(N⁻¹*b)*(N⁻¹*b)) := by
  rw [show N^2+a^2+b^2 =
      N^2*(1+(N⁻¹*a)*(N⁻¹*a)+(N⁻¹*b)*(N⁻¹*b)) by field_simp;ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq np.le]

theorem normalized_dir (qp : 0 < q) (sp : 0 < s) (np : 0 < N) (cap : q ≤ C*s*N)
    {x : ℝ} (b : |x| ≤ 2/s) : |N⁻¹*x| ≤ 2*C/q := by
  rw [abs_mul,abs_inv,abs_of_pos np]
  refine (mul_le_mul_of_nonneg_left b (inv_nonneg.mpr np.le)).trans ?_
  rw [←div_eq_inv_mul,←div_mul_eq_div_div]
  exact (div_le_div_iff₀ (by positivity) qp).mpr (by linarith only [cap])

end Level

/-- The Gaussian threshold involves the two added rows only through their
squares. The normalized derivative starts at degree two in horizontal
increments, which keeps the same 1/q bound in sparse and dense regimes. -/
theorem level_bound {vs : List (Params p × ℝ)}
    (cp : 0 < c) (cq : c ≤ q) (sp : 0 < s) (cn : 1 ≤ C) (up : 0 < u) (uc : u ≤ C*q)
    (np : 0 < columnNorm D j) (cap : q ≤ C*s*columnNorm D j)
    (ne : vs ≠ []) (len : vs.length ≤ 6)
    (bd : ∀ a ∈ vs, |a.1.1 j| ≤ 2/s ∧ |a.1.2 j| ≤ 2/s ∧ |a.2| ≤ 1/q) :
    |jet vs (fun z : Params p × ℝ => level D z.1.1 z.1.2 z.2 j) (0,u)| /
      columnNorm D j ≤ levelPrice c C / q := by
  let l₀ := ContinuousLinearMap.fst ℝ (Params p) ℝ
  let a := ContinuousLinearMap.snd ℝ (Params p) ℝ
  let b : Vec p →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let l := (columnNorm D j)⁻¹ • (b.comp ((ContinuousLinearMap.fst ℝ (Vec p) (Vec p)).comp l₀))
  let r := (columnNorm D j)⁻¹ • (b.comp ((ContinuousLinearMap.snd ℝ (Vec p) (Vec p)).comp l₀))
  have lz : l (0,u) = 0 := by change (columnNorm D j)⁻¹ * 0 = 0;simp
  have rz : r (0,u) = 0 := by change (columnNorm D j)⁻¹ * 0 = 0;simp
  have az : |a (0,u)| ≤ C*q := (abs_of_pos up).le.trans uc
  let f := ⇑a * Level.rad l r
  have h : (fun z : Params p × ℝ => level D z.1.1 z.1.2 z.2 j) =
      fun z => columnNorm D j * f z := by
    funext z
    rw [level,aug_norm,Level.rescale np]
    change z.2 * (columnNorm D j * Level.rad l r z) =
      columnNorm D j * (z.2 * Level.rad l r z)
    ring
  have hf : ContDiffAt ℝ ∞ f (0,u) := a.contDiff.contDiffAt.mul (Level.radius l r _).1
  rw [h,Level.times_const hf,abs_mul,abs_of_pos np,mul_div_cancel_left₀ _ np.ne']
  apply Level.normalized (P:=fun x => x ∈ vs) cp cq cn l r a lz rz az _ _
    ne (fun _ h => h) len
  · intro x hx
    exact ⟨Level.normalized_dir (cp.trans_le cq) sp np cap (bd x hx).1,
      Level.normalized_dir (cp.trans_le cq) sp np cap (bd x hx).2.1⟩
  · exact fun x hx => (bd x hx).2.2

end HD44.Six.Counts.SparseRank.Tilt.Jet
