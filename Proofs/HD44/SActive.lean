import HD44.SActiveGauss
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Canon
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Window Correction GaussianPair
open Counts.SparseRank Counts.SparseRank.Tilt
open Steps Tilt.Jet
open TrialPoly (pulse)
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {n p d : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {P : RowLaw p}
variable {D : Rows p p} {L : Fin d → Fin p → Params p} {diag : Bool}
variable {q η T a B s R : ℝ} {x₀ : Slot p → ℝ}

theorem rank_smooth (eq : scatter P n x₀ = gram D) (h : Central n D q η T a) :
    ContDiffAt ℝ ∞ (rank P n) ((x₀,0),cut n D q a) := by
  unfold rank cdf partialSum layer
  apply ContDiffAt.sum
  intro k hk
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.sum
  intro I hi
  exact gauss_smooth eq h (I:=I)
    ((mem_powersetCard.mp hi).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hk))) true

/-- The alternating sum is paid for by the sum of the individual costs.
Only derivatives on the selected positive minors are used. -/
theorem rank_by_blocks {ι : Type} [Fintype ι] (f : Jet.Frame ι (Full p))
    (eq : scatter P n x₀ = gram D) (h : Central n D q η T a) (k : ℕ) (b : Bool) :
    f.cost ((x₀,0),cut n D q a) k b (rank P n) ≤
      ∑ j ∈ Finset.range (order n p+1), ∑ I ∈ (univ : Finset (Fin p)).powersetCard j,
        f.cost ((x₀,0),cut n D q a) k b (gauss P n true I) := by
  let z : Full p := ((x₀,0),cut n D q a)
  let F (j : ℕ) := fun x => ∑ I ∈ (univ : Finset (Fin p)).powersetCard j,gauss P n true I x
  have hI (j) (hj : j ∈ Finset.range (order n p+1)) :
      ∀ I ∈ (univ : Finset (Fin p)).powersetCard j, ContDiffAt ℝ ∞ (gauss P n true I) z :=
    fun I hi => gauss_smooth eq h ((mem_powersetCard.mp hi).2.le.trans
      (Nat.le_of_lt_succ (mem_range.mp hj))) true
  have g (j) (hj : j ∈ Finset.range (order n p+1)) :
      ContDiffAt ℝ ∞ (F j) z := ContDiffAt.sum (hI j hj)
  refine le_trans (f.cost_sum z (Finset.range (order n p+1)) (fun j x => (-1:ℝ)^j * F j x)
    (fun j hj => contDiffAt_const.mul (g j hj)) k b) ?_
  apply sum_le_sum
  intro j hj
  rw [f.cost_sign z (g j hj)]
  exact f.cost_sum z _ _ (hI j hj) k b

theorem rank_cost (eq : scatter P n x₀ = gram D) (h : Central n D q η T a)
    (hd : d ≤ 6) (sl : SingleLane L) (bp : 1 ≤ B)
    (words : ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      ∀ vs : List (Axis p d), vs.length ≤ 10 →
      |jet (vs.map (vector n q L)) (gauss P n true I) ((x₀,0),cut n D q a)| ≤
        B^I.card * |diagonal n D q a I|) (l : Fin p) (sn : 0 ≤ s)
    (paid : (∑ k ∈ Finset.range (order n p+1),
      ∑ I ∈ (univ : Finset (Fin p)).powersetCard k,
        obsCharge n D q a (Jet.Frame.tenPrice B) (pulse l s) I) ≤ R) :
    (axes n q L l s sn).cost ((x₀,0),cut n D q a) 10 true (rank P n) ≤ R := by
  refine (rank_by_blocks _ eq h 10 true).trans (le_trans ?_ paid)
  refine sum_le_sum fun k hk => sum_le_sum fun I hi => ?_
  exact gauss_cost_all hd sl bp (fun ne => words I ne
    ((mem_powersetCard.mp hi).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hk)))) l sn

theorem rank_cost_nonempty (eq : scatter P n x₀ = gram D) (h : Central n D q η T a)
    (hd : d ≤ 6) (sl : SingleLane L) (bp : 1 ≤ B)
    (words : ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      ∀ vs : List (Axis p d), vs.length ≤ 10 →
      |jet (vs.map (vector n q L)) (gauss P n true I) ((x₀,0),cut n D q a)| ≤
        B^I.card * |diagonal n D q a I|) (l : Fin p) (sn : 0 ≤ s)
    (paid : (∑ k ∈ Finset.range (order n p),
      ∑ I ∈ (univ : Finset (Fin p)).powersetCard (k+1),
        obsCharge n D q a (Jet.Frame.tenPrice B) (pulse l s) I) ≤ R) :
    (axes n q L l s sn).cost ((x₀,0),cut n D q a) 10 true (rank P n) ≤ 1+R := by
  refine rank_cost eq h hd sl bp words l sn ?_
  rw [sum_range_succ',add_comm]
  refine add_le_add ?_ paid
  simp [obsCharge,diagonal_empty]

end HD44.Six.Osc.Cubic.Observed.Canon
