import HD44.TrialPolyPeak
import HD44.GJetDual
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

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

variable {s H K b ρ : ℝ}

open scoped ContDiff
variable {x₀ : Arr p} {r : ℝ} {wt : Weights p C}

open Steps Tilt.Jet
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {ι : Type} [Fintype ι] {z : ι → ℝ}

theorem iterated_jet {g : E → ℝ} (hg : ContDiffAt ℝ ∞ g x)
    (u : Fin k → E) :
    iteratedFDeriv ℝ k g x u = jet (List.ofFn fun i => u i.rev) g x := by
  induction k generalizing g with
  | zero => simp [jet,iteratedFDeriv_zero_apply]
  | succ k ih =>
    rw [List.ofFn_succ,Fin.rev_zero,jet]
    simp only [Fin.rev_succ]
    change _ = jet (List.ofFn fun i => Fin.init u i.rev) (along (u (Fin.last k)) g) x
    rw [← ih (smooth_along hg (u (Fin.last k)))
      (Fin.init u), iteratedFDeriv_succ_apply_right]
    let a := ContinuousLinearMap.apply ℝ ℝ (u (Fin.last k))
    have h : ContDiffAt ℝ (k:ℕ) (fderiv ℝ g) x :=
      (hg.fderiv_right (m:=∞) (by simp)).of_le (by
        change ((↑k:ℕ∞):WithTop ℕ∞) ≤ ((⊤:ℕ∞):WithTop ℕ∞)
        exact WithTop.coe_le_coe.mpr le_top)
    change _ = iteratedFDeriv ℝ k (a ∘ fderiv ℝ g) x (Fin.init u)
    rw [a.iteratedFDeriv_comp_left h le_rfl]
    rfl

def frame (q : ℝ) (J : ι → ℝ) (nn : ∀ i,0 ≤ J i) :
    Frame (Option ι) ((ι → ℝ) × ℝ) where
  axis
    | none => (0,q⁻¹)
    | some i => (basisVec i,0)
  mark
    | none => 0
    | some i => J i
  nn i := by cases i with | none => exact le_rfl | some i => exact nn i

def toll (J : ι → ℝ) (u : Fin k → ι) := 1 + ∑ i,J (u i)

theorem tree_price {J : ι → ℝ} (nn : ∀ i,0 ≤ J i)
    {R g : (ι → ℝ) × ℝ → ℝ} {w : (ι → ℝ) → ℝ}
    (hr : ContDiffAt ℝ ∞ R (z,w z)) (hg : ContDiffAt ℝ ∞ g (z,w z))
    (hw : ContDiffAt ℝ ∞ w z) (nz : vert R (z,w z) ≠ 0)
    (eq : ∀ᶠ y in 𝓝 z, R (y,w y) = t) (q : ℝ) (k : ℕ) :
    (∑ u : Fin k → ι,toll J u * |entryD (restrictGraph w g) z k u|) ≤
      (frame q J nn).tree (z,w z) R k true g := by
  let d := frame q J nn
  let e : (Fin k → ι) → (Fin k → Option ι) := fun u i => some (u i.rev)
  have he : Function.Injective e := by
    intro a b h
    funext i
    simpa [e] using congrFun h i.rev
  have hu : ContDiffAt ℝ ∞ (restrictGraph w g) z :=
    ContDiffAt.comp (g:=g) (f:=fun y => (y,w y)) z hg (contDiffAt_id.prodMk hw)
  rw [Frame.tree_eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.image e)) (fun u _ _ => mul_nonneg (add_nonneg zero_le_one
      (sum_nonneg fun i _ => d.fee_nn true (u i))) (abs_nonneg _)))
  rw [sum_image he.injOn]
  apply sum_le_sum
  intro u _
  rw [entryD,iterated_jet hu,graph_jet hr hg hw nz eq]
  have total : ∑ i,d.fee true (e u i) = ∑ i,J (u i) :=
    Equiv.sum_comp Fin.revPerm (fun i => J (u i))
  unfold toll
  change _ ≤ (1 + ∑ i,d.fee true (e u i)) * _
  rw [total]
  exact le_rfl

end HD44.Six.Counts.SparseRank.TrialPoly
