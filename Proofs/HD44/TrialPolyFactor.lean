import HD44.TrialPolyBlocks
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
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

open scoped ContDiff Matrix
abbrev Pair (n : ℕ) := Arr n × Arr n
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def mat (x : Arr n) : Square n := Matrix.of fun i j => x (i,j)
def forward (z : Pair n) : Square n := 1 + mat z.1 + mat z.1
def backward (z : Pair n) : Square n := 1 + mat (z.2-z.1) + mat (z.2-z.1)

def rem (z : Pair n) : Pair n :=
  (fun i => ∑ k,z.1 (i.1,k) * z.1 (i.2,k),
   fun i => ∑ k, (2*(z.2 (i.1,k)-z.1 (i.1,k))) * z.1 (k,i.2))
def sys (z : Pair n) : Pair n := z + rem z

theorem rem_smooth (n : ℕ) : ContDiff ℝ ∞ (@rem n) := by
  have a (i : Coord n) : ContDiff ℝ ∞ (fun z : Pair n => z.1 i) :=
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have b (i : Coord n) : ContDiff ℝ ∞ (fun z : Pair n => z.2 i) :=
    (contDiff_apply ℝ ℝ i).comp contDiff_snd
  exact (contDiff_pi.mpr (fun i => ContDiff.sum fun k _ => (a (i.1,k)).mul
    (a (i.2,k)))).prodMk (contDiff_pi.mpr (fun i => ContDiff.sum fun k _ =>
      (contDiff_const.mul ((b (i.1,k)).sub (a (i.1,k)))).mul (a (k,i.2))))

theorem rem_zero (n : ℕ) : HasFDerivAt (@rem n) (0 : Pair n →L[ℝ] Pair n) 0 := by
  have a (i : Coord n) : DifferentiableAt ℝ (fun z : Pair n => z.1 i) 0 :=
    ((contDiff_apply ℝ ℝ i).comp (contDiff_fst (n := 1))).differentiable le_rfl _
  have b (i : Coord n) : DifferentiableAt ℝ (fun z : Pair n => z.2 i) 0 :=
    ((contDiff_apply ℝ ℝ i).comp (contDiff_snd (n := 1))).differentiable le_rfl _
  have h (f : Coord n → Fin n → Pair n → ℝ)
      (d : ∀ i k,HasFDerivAt (f i k) (0 : Pair n →L[ℝ] ℝ) 0) :
      HasFDerivAt (fun z i => ∑ k,f i k z) (0 : Pair n →L[ℝ] Arr n) 0 := by
    apply (hasFDerivAt_pi (φ := fun i z => ∑ k,f i k z) (φ' := fun _ => 0)).mpr
    intro i
    simpa using HasFDerivAt.sum (u := univ) (fun k _ => d i k)
  refine (h (fun i k z => z.1 (i.1,k) * z.1 (i.2,k)) ?_).prodMk
    (h (fun i k z => (2*(z.2 (i.1,k)-z.1 (i.1,k))) * z.1 (k,i.2)) ?_)
  · intro i k
    simpa using (a (i.1,k)).hasFDerivAt.mul (a (i.2,k)).hasFDerivAt
  · intro i k
    simpa using (((b (i.1,k)).sub (a (i.1,k))).const_mul 2).hasFDerivAt.mul
      (a (k,i.2)).hasFDerivAt

theorem solutions (n : ℕ) : ∃ g : Pair n → Pair n, g 0 = 0 ∧
    ContDiffAt ℝ ∞ g 0 ∧ ∀ᶠ u in 𝓝 0, sys (g u) = u := by
  have s : ContDiffAt ℝ ∞ (@sys n) 0 := (contDiff_id.add (rem_smooth n)).contDiffAt
  have d : HasFDerivAt (@sys n)
      ((ContinuousLinearEquiv.refl ℝ (Pair n)) : Pair n →L[ℝ] Pair n) 0 := by
    simpa only [add_zero] using (hasFDerivAt_id (𝕜 := ℝ) (0:Pair n)).add (rem_zero n)
  have o : (1:WithTop ℕ∞) ≤ ∞ := by simp
  have e : sys (0:Pair n) = 0 := by ext <;> simp [sys,rem]
  refine ⟨s.localInverse d o, ?_, ?_, ?_⟩
  · simpa only [e] using s.localInverse_apply_image d o
  · simpa only [e] using s.to_localInverse d o
  · simpa only [e] using (s.hasStrictFDerivAt' d o).eventually_right_inverse

end HD44.Six.Counts.SparseRank.TrialPoly
