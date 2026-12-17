import HD44.XCDiff
import HD44.XCScale
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
open Tilt
open TrialPoly (Coord Arr)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {x : Slot p → ℝ} {D : Rows m p}


open TrialPoly (entryD basisVec covar)
variable {ι : Type} [Fintype ι] {f : (Slot p → ℝ) → ℝ}

theorem at_translate (sm : ContDiffAt ℝ ∞ f x)
    (g : (ι → ℝ) →L[ℝ] (Slot p → ℝ)) (u : Fin k → ι) :
    entryD (fun v => f (x + g v)) 0 k u =
      iteratedFDeriv ℝ k f x (fun i => g (basisVec (u i))) := by
  let F := fun z => f (x+z)
  have h : ContDiffAt ℝ (k:ℕ) F (g 0) := by
    rw [map_zero]
    have h0 : ContDiffAt ℝ ∞ f (x+0) := by simpa
    exact (h0.comp 0 (contDiffAt_const.add contDiffAt_id)).of_le (by exact_mod_cast (show (k:ℕ∞) ≤ ⊤ from le_top))
  have hc := h.comp 0 g.contDiff.contDiffAt
  obtain ⟨U,op,xu,hU⟩ := h.contDiffOn' le_rfl (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ _),Set.univ_inter] at hU
  have og := op.preimage g.continuous
  have h1 := g.iteratedFDerivWithin_comp_right (x:=0) hU op.uniqueDiffOn og.uniqueDiffOn xu
    (i:=k) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv og.uniqueDiffOn hc xu,
      iteratedFDerivWithin_eq_iteratedFDeriv op.uniqueDiffOn h xu] at h1
  change iteratedFDeriv ℝ k (F ∘ g) 0 (fun i => basisVec (u i)) = _
  rw [h1,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    map_zero]
  unfold F
  rw [iteratedFDeriv_comp_add_left,add_zero]

def covInsert (p : ℕ) : Arr p →L[ℝ] (Slot p → ℝ) :=
  ContinuousLinearMap.pi (fun s => match s with
    | .cov i j => ContinuousLinearMap.proj (i,j)
    | _ => 0)

def flipSign (s : Slot p) := if isThird s then (-1:ℝ) else 1
def flipThird (p : ℕ) : (Slot p → ℝ) →L[ℝ] (Slot p → ℝ) :=
  ContinuousLinearMap.pi (fun s => flipSign s • ContinuousLinearMap.proj s)

theorem flipThird_basis (s : Slot p) : flipThird p (basisVec s) = flipSign s • basisVec s := by
  funext i
  by_cases h : s = i <;> simp [flipThird,basisVec,h]

theorem covInsert_basis (c : Coord p) : covInsert p (basisVec c) = basisVec (covar c) := by
  funext i
  cases i <;> rcases c with ⟨j,k⟩ <;> simp [covInsert,basisVec,covar]

theorem flipThird_prod (u : Fin k → Slot p) (single : SingleThird u) :
    (∏ i, flipSign (u i)) = -1 := by
  obtain ⟨i,hi,other⟩ := single
  rw [prod_eq_single i]
  · simp only [flipSign,hi,if_true]
  · intro l _ ne
    have c := other l ne
    cases hl : u l <;> simp [hl,isCov,flipSign,isThird] at *
  · simp

end HD44.Six.Counts.SparseRank.Pop
