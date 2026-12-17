import HD44.GJetTree
import HD44.GJetFixed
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
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]
namespace Frame
variable (d : Frame ι E) (z : E) {f g : E → ℝ}

theorem zero_cost (k : ℕ) (b : Bool) : d.cost z k b (fun _ => 0) = 0 := by
  induction k generalizing b with
  | zero => simp [cost]
  | succ k ih =>
    have a (i : ι) : along (d.axis i) (fun _ : E => (0:ℝ)) = fun _ => 0 := by
      funext x
      simp [along]
    simp [cost,a,ih]

theorem cost_sum {ξ : Type} (S : Finset ξ) (F : ξ → E → ℝ)
    (h : ∀ a ∈ S, ContDiffAt ℝ ∞ (F a) z) (k : ℕ) (b : Bool) :
    d.cost z k b (fun x => ∑ a ∈ S,F a x) ≤ ∑ a ∈ S,d.cost z k b (F a) := by
  induction S using Finset.induction_on with
  | empty => simp [d.zero_cost z]
  | @insert a S ha ih =>
    have h' : ∀ a ∈ S, ContDiffAt ℝ ∞ (F a) z := fun x hx => h x (mem_insert_of_mem hx)
    have g : ContDiffAt ℝ ∞ (fun x => ∑ a ∈ S,F a x) z := ContDiffAt.sum h'
    simp only [sum_insert ha]
    exact (d.cost_add z (h a (mem_insert_self ..)) g k b).trans (add_le_add le_rfl (ih h'))

theorem cost_sign (hf : ContDiffAt ℝ ∞ f z) (j k : ℕ) (b : Bool) :
    d.cost z k b (fun x => (-1:ℝ)^j * f x) = d.cost z k b f := by
  rcases neg_one_pow_eq_or ℝ j with e|e
  · simp [e]
  · simp only [e,neg_one_mul]
    exact d.cost_neg z hf k b

end Frame

variable [NeZero m] [NeZero n] [NeZero p]


theorem rank_by_diagonal {ι : Type} [Fintype ι] (d : Frame ι (Params p × ℝ))
    (h : Central n D q η T α) (k : ℕ) (b : Bool) :
    d.cost (0,cut n D q α) k b (rankFn n D) ≤
      ∑ j ∈ range (order n p+1), ∑ I ∈ (univ : Finset (Fin p)).powersetCard j,
        d.cost (0,cut n D q α) k b (directDiag D I) := by
  let z := ((0:Params p),cut n D q α)
  let F (j : ℕ) := fun x => ∑ I ∈ (univ : Finset (Fin p)).powersetCard j, directDiag D I x
  have hI (j) (hj : j ∈ range (order n p+1)) : ∀ I ∈ (univ : Finset (Fin p)).powersetCard j,
      ContDiffAt ℝ ∞ (directDiag D I) z := by
    intro I hi
    exact directDiag_smooth h ((mem_powersetCard.mp hi).2.le.trans
      (Nat.le_of_lt_succ (mem_range.mp hj)))
  have g (j) (hj : j ∈ range (order n p+1)) : ContDiffAt ℝ ∞ (F j) z := ContDiffAt.sum (hI j hj)
  refine le_trans (d.cost_sum z (range (order n p+1)) (fun j x => (-1:ℝ)^j * F j x)
    (fun j hj => contDiffAt_const.mul (g j hj)) k b) ?_
  apply sum_le_sum
  intro j hj
  rw [d.cost_sign z (g j hj)]
  exact d.cost_sum z _ _ (hI j hj) k b

end HD44.Six.Counts.SparseRank.Tilt.Jet
