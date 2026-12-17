import HD44.TrialTaylor
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

variable {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℝ} {x : ι → ℝ} {v : ℝ}

def basisVec (j : ι) : ι → ℝ := fun i => if j = i then 1 else 0

def entryD (f : (ι → ℝ) → ℝ) (x : ι → ℝ) (k : ℕ) (u : Fin k → ι) :=
  iteratedFDeriv ℝ k f x (fun i => basisVec (u i))

theorem diag_expand (f : (ι → ℝ) → ℝ) (y x : ι → ℝ) (k : ℕ) :
    iteratedFDeriv ℝ k f y (fun _ => x) =
      ∑ u : Fin k → ι, entryD f y k u * ∏ i,x (u i) := by
  have eq : x = ∑ j : ι, x j • basisVec j := by
    funext i
    simp [Finset.sum_apply,basisVec,mul_ite]
  let D := iteratedFDeriv ℝ k f y
  refine (congrArg D (funext fun _ => eq)).trans ?_
  rw [D.map_sum (α:=fun _ => ι) (fun _ j => x j • basisVec j)]
  apply sum_congr rfl
  intro g _
  rw [D.map_smul_univ (fun i => x (g i)) (fun i => basisVec (g i)),smul_eq_mul,mul_comm]
  rfl

theorem line_deriv (hv : v ∈ unitSeg) (hf : ContDiffAt ℝ 4 f (v • x)) (hk : k ≤ 4) :
    iteratedDerivWithin k (fun t : ℝ => f (t • x)) unitSeg v =
      ∑ u : Fin k → ι, entryD f (v • x) k u * ∏ i,x (u i) := by
  let g : ℝ →L[ℝ] (ι → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have h : ContDiffAt ℝ (k:ℕ) f (g v) := hf.of_le (by exact_mod_cast hk)
  have hc := h.comp v g.contDiff.contDiffAt
  obtain ⟨U,op,xu,hU⟩ := h.contDiffOn' le_rfl (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ _),Set.univ_inter] at hU
  have og := op.preimage g.continuous
  have h1 := g.iteratedFDerivWithin_comp_right (x:=v) hU op.uniqueDiffOn og.uniqueDiffOn xu
    (i:=k) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv og.uniqueDiffOn hc xu,
      iteratedFDerivWithin_eq_iteratedFDeriv op.uniqueDiffOn h xu] at h1
  change iteratedDerivWithin k (f ∘ g) unitSeg v = _
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_eq_iteratedFDeriv (show UniqueDiffOn ℝ unitSeg from uniqueDiffOn_Icc zero_lt_one) hc hv,h1,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [show g 1 = x by simp [g]]
  exact diag_expand f (g v) x k

theorem line_cubic (hf : ContDiffAt ℝ 4 f 0) (x : ι → ℝ) :
    cubic (fun t : ℝ => f (t • x)) = f 0 +
      (∑ u : Fin 1 → ι, entryD f 0 1 u * ∏ i,x (u i)) +
      (∑ u : Fin 2 → ι, entryD f 0 2 u * ∏ i,x (u i))/2 +
      (∑ u : Fin 3 → ι, entryD f 0 3 u * ∏ i,x (u i))/6 := by
  have h : ContDiffAt ℝ 4 f ((0:ℝ) • x) := by simpa
  have hv : (0:ℝ) ∈ unitSeg := ⟨le_rfl,zero_le_one⟩
  unfold cubic
  rw [taylorWithinEval_succ,taylorWithinEval_succ,taylorWithinEval_succ,
      taylor_within_zero_eval,line_deriv hv h (by decide : 1 ≤ 4),
      line_deriv hv h (by decide : 2 ≤ 4),line_deriv hv h (by decide : 3 ≤ 4)]
  norm_num [Nat.factorial,smul_eq_mul]
  ring

end HD44.Six.Counts.SparseRank.TrialPoly
