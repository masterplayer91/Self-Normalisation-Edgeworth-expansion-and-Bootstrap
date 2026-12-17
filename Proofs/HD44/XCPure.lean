import HD44.XCOrigin
import HD44.XCTaylor
import HD44.XCEven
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

def covWord (u : Fin k → Coord p) := fun i => covar (u i)
def evenPart (x : Slot p → ℝ) (s : Slot p) := if isThird s then 0 else x s

theorem cov_sum (g : (Fin k → Slot p) → ℝ) :
    (∑ u : Fin k → Coord p, |g (covWord u)|) ≤ ∑ u,|g u| := by
  have hi : Function.Injective (covWord (p:=p) (k:=k)) := by
    intro u v eq
    funext i
    have e := congrFun eq i
    simp only [covWord,covar,Slot.cov.injEq] at e
    exact Prod.ext e.1 e.2
  rw [←sum_image hi.injOn (f:=fun u => |g u|)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)

theorem single_cons (u : Fin k → Coord p) (s : Slot p) (hs : isThird s) :
    SingleThird (Fin.cons s (covWord u)) := by
  refine ⟨0,by simpa,?_⟩
  intro l ne
  cases l using Fin.cases with
  | zero => contradiction
  | succ i => simp [covWord, covar, isCov]

theorem cov_flow (sm : ContDiffAt ℝ ∞ (movingFace P n q a j) (-Osc.Cubic.Observed.delta P n))
    (u : Fin k → Coord p) :
    flow (movingFace P n q a j) (Osc.Cubic.Observed.delta P n) k (covWord u) 0 =
      ∑ s, evenPart (Osc.Cubic.Observed.delta P n) s *
        entryD (movingFace P n q a j) (-Osc.Cubic.Observed.delta P n) (k+1) (Fin.cons s (covWord u)) := by
  rw [flow,path_zero]
  apply sum_congr rfl; intro s _
  by_cases hs : isThird s
  · simp only [single_zero sm (single_cons u s hs),mul_zero]
  simp only [evenPart,hs,if_false]

theorem pure_mass (ap : 0 ≤ A) (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (rs : goalRate n p ≤ 1) (fac : Factor P F) (hk : k ≤ 2)
    (good : GoodPath n (movingFace P n q a j) (Osc.Cubic.Observed.delta P n) A) :
    √(Dsize n p) * (∑ u : Fin k → Coord p,
      |entryD (movingFace P n q a j) 0 k (covWord u) - entryD (chart n F q a j) 0 k u|) ≤
      ((1+4*M)^2*A + (1+4*M)*A) * eps n p ^ 2 := by
  let f := movingFace P n q a j
  let x := Osc.Cubic.Observed.delta P n
  have sm : MassSmooth n f (-x) A := by
    simpa only [path_zero] using good 0 ⟨le_rfl,zero_le_one⟩
  let B := eps n p * (1+4*M)
  let C := eps n p ^ 2 * (1+4*M)
  have ep := eps_pos (n:=n) (p:=p)
  have bn : 0 ≤ B := by unfold B; positivity
  have cn : 0 ≤ C := by unfold C; positivity
  have xb (s : Slot p) : |evenPart x s| ≤ C := by
    unfold evenPart
    split
    · rwa [abs_zero]
    exact even_delta mn mom rs s (by assumption)
  let rem := fun u => entryD f 0 k u - flow f x k u 0 - entryD f (-x) k u
  let lin := fun u => ∑ s, evenPart x s * entryD f (-x) (k+1) (Fin.cons s u)
  have h₁ := second_shift ap bn (delta_bound mn mom rs) good hk
  have h₂ := along_sum (entryD f (-x) (k+1)) cn xb (sm.2 k (by omega))
  have r : √(Dsize n p) * (∑ u, |rem (covWord u)|) ≤ B*(B*A) :=
    (mul_le_mul_of_nonneg_left (cov_sum rem) (sqrt_nonneg _)).trans h₁
  have l : √(Dsize n p) * (∑ u, |lin (covWord u)|) ≤ C*A :=
    (mul_le_mul_of_nonneg_left (cov_sum lin) (sqrt_nonneg _)).trans h₂
  refine le_trans ?_ ((add_le_add r l).trans_eq (by unfold B C; ring))
  rw [←mul_add,←sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply sum_le_sum; intro u _
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  rw [←covInsert_entry fac sm.1]
  congr 1
  change entryD f 0 k (covWord u) - entryD f (-x) k (covWord u) =
    rem (covWord u) + lin (covWord u)
  unfold rem
  rw [show flow f x k (covWord u) 0 = lin (covWord u) from cov_flow sm.1 u]
  ring

theorem third_mass (ap : 0 ≤ A) (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (rs : goalRate n p ≤ 1) (hk : k ≤ 2)
    (good : GoodPath n (movingFace P n q a j) (Osc.Cubic.Observed.delta P n) A) :
    √(Dsize n p) * (∑ u, if SingleThird u then |entryD (movingFace P n q a j) 0 k u|
      else 0) ≤ (1+4*M)*A * eps n p := by
  have sm := good 0 ⟨le_rfl,zero_le_one⟩
  rw [path_zero] at sm
  have ep := eps_pos (n:=n) (p:=p)
  have h := first_shift ap (by positivity) (delta_bound mn mom rs) good (show k ≤ 3 by omega)
  refine le_trans ?_ (h.trans_eq (by ring))
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply sum_le_sum; intro u _
  split
  · rw [single_zero sm.1 (by assumption),sub_zero]
  exact abs_nonneg _

end HD44.Six.Counts.SparseRank.Pop
