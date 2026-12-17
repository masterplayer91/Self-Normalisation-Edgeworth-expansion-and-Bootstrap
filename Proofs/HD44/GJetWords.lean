import HD44.GJetPlain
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

variable [NeZero m] [NeZero n] [NeZero p]


variable {L : Fin k → Fin p → Params p} {J : Fin p → ℝ} {s : ℝ}
variable {W : Weights p C} {H r : ℝ} {c : Tuple p k → ℝ} {τ : Tuple p k → Term p}

open OrdinaryWildThreeHalves.AdaptiveSieve (toll all_tolls)

def Active (I : Finset (Fin p)) {k : ℕ} : Option (Fin k × Fin p) → Prop
  | none => True
  | some (_,j) => j ∈ I

def unmarked (q s : ℝ) (L : Fin k → Fin p → Params p) :=
  axes q s L (fun _ => 0) (fun _ => le_rfl)

def WordBound (I : Finset (Fin p)) (q s : ℝ) (L : Fin k → Fin p → Params p)
    (u : ℝ) (g : Params p × ℝ → ℝ) (a : ℕ) (H : ℝ) :=
  ∀ vs : List (Option (Fin k × Fin p)), vs.length ≤ a →
    (∀ i ∈ vs, Active I i) →
      |jet (vs.map (unmarked q s L).axis) g (0,u)| ≤ H

lemma depends_along {g : Params p × ℝ → ℝ} (hg : Depends I g) (v : Params p × ℝ) :
    Depends I (along v g) := by
  intro x y e h
  have a : (fun z => g (z+x)) = fun z => g (z+y) := by
    funext z
    apply hg
    · simp [e]
    intro j hj
    simp [(h j hj).1,(h j hj).2]
  have b := congrArg (fun f => fderiv ℝ f (0:Params p × ℝ)) a
  simp only [fderiv_comp_add_right,zero_add] at b
  exact DFunLike.congr_fun b v

lemma depends_vanish {g : Params p × ℝ → ℝ} (hg : Depends I g)
    (sl : SingleLane L) (q s : ℝ) (l : Fin k) (j : Fin p) (h : j ∉ I) :
    along ((unmarked q s L).axis (some (l,j))) g = fun _ => 0 := by
  apply Frame.vanish
  intro x t
  apply hg
  · simp [unmarked,axes]
  intro i hi
  have ne : i ≠ j := by rintro rfl; contradiction
  simp [unmarked,axes,(sl l j i ne).1,(sl l j i ne).2]

theorem branch_sum (X : Option (Fin k × Fin p) → ℝ)
    (bound : ∀ i, Active I i → X i ≤ H)
    (off : ∀ l j, j ∉ I → X (some (l,j)) = 0) :
    ∑ i,X i ≤ (1 + k*(I.card:ℝ))*H := by
  rw [Fintype.sum_option,Fintype.sum_prod_type,add_mul,one_mul,mul_assoc]
  refine add_le_add (bound none trivial) ?_
  calc
    _ ≤ ∑ _l : Fin k,(I.card:ℝ)*H := by
      apply sum_le_sum
      intro l _
      rw [← sum_subset (subset_univ I) (fun j _ h => off l j h)]
      exact (sum_le_sum (fun j hj => bound (some (l,j)) hj)).trans_eq (by simp)
    _ = _ := by simp

theorem word_cost (sl : SingleLane L) {g : Params p × ℝ → ℝ} (hg : Depends I g)
    {u : ℝ} {a : ℕ} (hc : WordBound I q s L u g a H) :
    (unmarked q s L).cost (0,u) a false g ≤
      (2+k*(I.card:ℝ))^a * H := by
  let d := unmarked q s L
  induction a generalizing g with
  | zero =>
    rw [pow_zero,one_mul]
    exact hc [] le_rfl (by simp)
  | succ a ih =>
    have h0 : |g (0,u)| ≤ H := hc [] (Nat.zero_le _) (by simp)
    have ah : 1 ≤ (2+k*(I.card:ℝ))^a := one_le_pow₀ (by
      have : 0 ≤ (k:ℝ)*I.card := by positivity
      linarith)
    have h1 := h0.trans (le_mul_of_one_le_left ((abs_nonneg _).trans h0) ah)
    have bs := branch_sum (I:=I) (H:=(2+k*(I.card:ℝ))^a * H)
      (fun i => d.cost (0,u) a false (along (d.axis i) g)) (by
        intro i hi
        apply ih (depends_along hg _)
        intro vs len mem
        exact hc (i::vs) (Nat.succ_le_succ len) (by
          intro j hj
          rcases List.mem_cons.mp hj with rfl|e
          · exact hi
          · exact mem j e)) (by
        intro l j hj
        dsimp only [d]
        rw [depends_vanish hg sl q s l j hj,Frame.zero_cost])
    rw [Frame.cost]
    simp only [Frame.fee,Bool.false_eq_true,↓reduceIte,zero_mul,add_zero]
    exact (add_le_add h1 bs).trans_eq (by ring)

end HD44.Six.Counts.SparseRank.Tilt.Jet
