import HD44.WZChartDef
import HD44.RBlockCostsObservedGram
import HD44.OrderCost
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open TrialPoly
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m : ℕ} [NeZero n] [NeZero p] {Y : Rows n p}
variable {D : Rows m p} {I : Finset (Fin p)} {x : Arr p}

open Osc.Cubic.Observed (square_factor minor_hits mask_rows)

/-- Only the selected columns need an n-row realization. Embed the
minor into n columns, pad by zeros, and take a square Gram factor. -/
theorem minor_realizes (hi : I.card ≤ n) (eq : scatterAt Y x = gram D) :
    ∃ R : Rows n p, realizes Y x I R := by
  have c : Fintype.card I ≤ Fintype.card (Fin n) := by simpa using hi
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le c
  let A : Rows m n := fun r => Function.extend e (fun i : I => D r i) 0
  have he (r : Fin m) (i : I) : A r (e i) = D r i :=
    e.injective.extend_apply (fun j : I => D r j) 0 i
  obtain ⟨B,hB⟩ := square_factor A
  let R : Rows n p := fun r i => if h : i ∈ I then B r (e ⟨i,h⟩) else 0
  refine ⟨R,?_⟩
  intro i hi j hj
  rw [eq]
  have eij := congrFun (congrFun hB (e ⟨i,hi⟩)) (e ⟨j,hj⟩)
  simpa only [R,gram,dif_pos hi,dif_pos hj,he] using eij.symm

theorem minor_hits_rect (hi : I.card ≤ n) (eq : scatterAt Y x = gram D) (r : ℝ) :
    hits (TrialPoly.repr Y x I) r I = hits D r I := by
  have ex := minor_realizes hi eq
  rw [TrialPoly.repr,dif_pos ex]
  have g : ∀ i ∈ I,∀ j ∈ I,gram ex.choose i j = gram D i j := by
    intro i a j b
    rw [ex.choose_spec i a j b,eq]
  exact (minor_hits ex.choose I r).symm.trans
    ((congrFun (hits_gram (mask_rows g) r) I).trans (minor_hits D I r))

theorem rank_gram_rect (ord : order n p ≤ n) (eq : scatterAt Y x = gram D) :
    TrialPoly.rank Y x = cdfAt n D := by
  funext r
  unfold TrialPoly.rank cdfAt partialSum layer
  apply sum_congr rfl
  intro k hk
  apply congrArg (_ * ·)
  apply sum_congr rfl
  intro J hJ
  have js := (mem_powersetCard.mp hJ).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hk))
  exact minor_hits_rect (js.trans ord) eq r

theorem chart_rect (ord : order n p ≤ n) (eq : scatterAt Y x = gram D)
    (q t : ℝ) (j : Fin p) :
    TrialPoly.chart Y q t j x = cut n D q t * columnNorm D j / √(n:ℝ) := by
  rw [TrialPoly.chart,crossing,rank_gram_rect ord eq,eq,norm_gram]
  rfl

/-- The two appended rows move the sparse cutoff and the selected
standard deviation exactly as prescribed by the fitted chart. -/
theorem chart_shift (ord : order n p ≤ n) (Y : Rows n p) (q t : ℝ)
    (j : Fin p) (i l : Fin n) (s w : ℝ) :
    TrialPoly.chart Y q t j (s^2 • shiftArr Y i + w^2 • shiftArr Y l) =
      cut n (extendRows (trim Y) (trim Y i) (trim Y l) s w) q t *
      columnNorm (extendRows (trim Y) (trim Y i) (trim Y l) s w) j / √(n:ℝ) :=
  chart_rect ord (shiftArr_scatter Y i l s w) q t j

/-- The logarithmic truncation fits in n rows for every positive sample
size, including n = 1. No asymptotic rate restriction is required. -/
theorem order_le_rows (n p : ℕ) [NeZero n] [NeZero p] : order n p ≤ n := by
  have hn : 1 ≤ n := NeZero.pos n
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have z := (Uniform.Cubic.log_dim_room (n:=n) (p:=p)).1
  have b : ⌈logInv n p⌉₊ ≤ n-1 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub hn,Nat.cast_one]
    linarith only [np,z,Real.log_le_sub_one_of_pos (zero_lt_one.trans_le np)]
  exact (order_bounds n p).2.trans (by omega)

theorem chart_shift_exact (Y : Rows n p) (q t : ℝ)
    (j : Fin p) (i l : Fin n) (s w : ℝ) :
    TrialPoly.chart Y q t j (s^2 • shiftArr Y i + w^2 • shiftArr Y l) =
      cut n (extendRows (trim Y) (trim Y i) (trim Y l) s w) q t *
      columnNorm (extendRows (trim Y) (trim Y i) (trim Y l) s w) j / √(n:ℝ) :=
  chart_shift (order_le_rows n p) Y q t j i l s w

end HD44.Six.Counts.SparseRank.Tiles
