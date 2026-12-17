import HD44.XLowMarks
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Osc.Cubic.Observed
open Uniform.Cubic (On selectSigns select_abs signDir extendI len pair)
open TrialPoly (Coord Arr entryD innerBall ball_meas)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {n p m k l : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C H G B Z E J : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {X : Rows n p} {s θ d z : Vec p} {x v : I → ℝ}
variable {ι : Type} [Fintype ι]

open TrialPoly (covar)
variable {α : Fin p → ℂ} {β : Slot p → ℂ} {j' : ι → Slot p} {w : ι → ℂ}


variable {u : ℝ}

theorem mark_size (low : LowJets P n α u) (hc : Fintype.card ι ≤ 3) (j : ι → Slot p) :
    (univ = (∅ : Finset ι) → ‖row0 P n α - 1‖ ≤ 11*u^2) ∧
    (∀ i, univ = {i} → ‖row1 P n α (j i)‖ ≤ 11*u^2 ∧ ‖rowU P n α (j i)‖ ≤ 2*u^3) ∧
    (∀ i l, univ = {i,l} → i ≠ l →
      ‖row2 P n α (j i) (j l)+row2 P n α (j l) (j i)‖ ≤ 11*u^2 ∧
      ‖rowV P n α (j i) (j l)+rowV P n α (j l) (j i)‖ ≤ 2*u^3) := by
  have h (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
      ‖qMark univ (row0 P n α - 1) (fun i => row1 P n α (j i))
        (fun i l => row2 P n α (j i) (j l)) z‖ ≤ 11*u^2 := by
    refine le_trans (le_of_eq ?_) (low ι hc j z hz).2.1
    unfold pureMark qMark
    congr 1
    ring
  obtain ⟨a,b,c⟩ := qMark_bound univ h
  have d := qMark_bound (univ : Finset ι) (c:=0) (L:=fun i => rowU P n α (j i))
    (Q:=fun i l => rowV P n α (j i) (j l)) (B:=2*u^3) (fun z hz => (low ι hc j z hz).2.2)
  exact ⟨a,fun i hi => ⟨b i hi,d.2.1 i hi⟩,
    fun i l hi il => ⟨c i l hi il,d.2.2 i l hi il⟩⟩

theorem term_size (low : LowJets P n α u) :
    ‖row0 P n α - 1‖ ≤ 11*u^2 ∧
    (∀ s, ‖term1 P n α s‖ ≤ if isCov s then 11*u^2 else if isThird s then 2*u^3 else 0) ∧
    (∀ s t, ‖term2 P n α s t + term2 P n α t s‖ ≤
      if isCov s ∧ isCov t then 11*u^2 else if SingleThird ![s,t] then 2*u^3 else 0) := by
  refine ⟨(mark_size low (ι:=Fin 0) (by simp) Fin.elim0).1 (by simp),?_,?_⟩
  · intro s
    obtain ⟨l,h⟩ := (mark_size low (ι:=Fin 1) (by simp) ![s]).2.1 0 (by decide)
    change ‖row1 P n α s‖ ≤ _ at l
    change ‖rowU P n α s‖ ≤ _ at h
    unfold term1
    split_ifs with a b
    · have no : ¬isThird s := by cases s <;> simp_all [isThird,isCov]
      rw [rowU_zero no,add_zero];exact l
    · rw [row1_zero a,zero_add];exact h
    · rw [row1_zero a,rowU_zero b,add_zero,norm_zero]
  · intro s t
    obtain ⟨l,h⟩ := (mark_size low (ι:=Fin 2) (by simp) ![s,t]).2.2 0 1 (by ext i;fin_cases i <;> simp) (by decide)
    change ‖row2 P n α s t + row2 P n α t s‖ ≤ _ at l
    change ‖rowV P n α s t + rowV P n α t s‖ ≤ _ at h
    unfold term2
    rw [add_add_add_comm]
    split_ifs with a b
    · have none (s : Slot p) (q : isCov s) : ¬isThird s := by
        cases s <;> simp_all [isThird,isCov]
      rw [rowV_zero (s:=s) (l:=t) (fun i => none _ a.2 i.2),
          rowV_zero (s:=t) (l:=s) (fun i => none _ a.1 i.2),add_zero,add_zero]
      exact l
    · rw [row2_zero a,row2_zero (fun i => a i.symm),add_zero,zero_add]
      exact h
    · have x : ¬ (isCov s ∧ isThird t) := by
        rintro ⟨hs,ht⟩
        exact b ⟨1,ht,by intro i ih;fin_cases i;exact hs;contradiction⟩
      have y : ¬ (isCov t ∧ isThird s) := by
        rintro ⟨ht,hs⟩
        exact b ⟨0,hs,by intro i ih;fin_cases i;contradiction;exact ht⟩
      rw [row2_zero a,row2_zero (fun i => a i.symm),rowV_zero x,rowV_zero y]
      simp

theorem pure_contraction (P : RowLaw p) (n : ℕ) [NeZero n] (F : Mat p) (q a : ℝ) (θ d : Vec p)
    (α : Fin p → ℂ) :
    contraction (row0 P n α) (fun i => term1 P n α (covar i))
      (fun i j => term2 P n α (covar i) (covar j)) (baseOne n F q a θ d) (baseTwo n F q a θ d) =
      baseModel P n F q a θ d α := by
  have t (i : Coord p) : ¬ isThird (covar i) := id
  have hu (i : Coord p) : rowU P n α (covar i) = 0 := rowU_zero (t i)
  have hv (i j : Coord p) : rowV P n α (covar i) (covar j) = 0 := rowV_zero (fun h => t j h.2)
  simp only [baseModel,term1,term2,hu,hv,add_zero]

end HD44.Six.Counts.SparseRank.Pop
