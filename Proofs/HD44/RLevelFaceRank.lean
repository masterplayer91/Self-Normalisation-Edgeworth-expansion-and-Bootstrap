import HD44.RLevelFaceAdd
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
open Uniform.Cubic (faceWave On signDir contract faceScore)
open Wild45 (W₁ W₂)
open Tilt.Jet (influence)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ y : ℝ} {q t : ℝ} {f : Score p} {j : Fin p}
variable {ω : Weights p C} {I : Finset (Fin p)} {s θ d : Vec p}

open scoped ContDiff
open Steps Tilt.Jet
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R g : E × ℝ → ℝ} {z : E × ℝ}
variable {η T : ℝ} {x₀ : Arr p} {D : Rows n p}

variable {wt : Weights p A} {a u : ℝ} {r : Fin p}

theorem centered_triangular (eq : scatterAt Y x₀ = gram D)
    (ctrl : Tilt.Central n D q η T t) (rp : 0 < u)
    (N : (Spec p → ℝ) → ℝ)
    (sign : ∀ (g : Spec p → ℝ), ContDiffAt ℝ ∞ g (0,u) →
      ∀ l : ℕ,N (fun x => (-1:ℝ)^l * g x) = N g)
    (sum : ∀ {ξ : Type} (S : Finset ξ) (F : ξ → Spec p → ℝ),
      (∀ i ∈ S,ContDiffAt ℝ ∞ (F i) (0,u)) →
      N (fun x => ∑ i ∈ S,F i x) ≤ ∑ i ∈ S,N (F i)) :
    N (centeredRank Y x₀) ≤ ∑ l ∈ range (order n p+1),
      ∑ I ∈ (univ : Finset (Fin p)).powersetCard l,N (block Y x₀ I) := by
  let F (l : ℕ) := fun z => ∑ I ∈ (univ : Finset (Fin p)).powersetCard l, block Y x₀ I z
  have hI (l) (hl : l ∈ range (order n p+1)) : ∀ I ∈ (univ : Finset (Fin p)).powersetCard l,
      ContDiffAt ℝ ∞ (block Y x₀ I) (0,u) := by
    intro I hi
    have h := (mem_powersetCard.mp hi).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hl))
    exact block_smooth eq ctrl.gate.safeX rp (ctrl.reg I h).some
  have hs (l) (hl : l ∈ range (order n p+1)) : ContDiffAt ℝ ∞ (F l) (0,u) :=
    ContDiffAt.sum (hI l hl)
  refine le_trans (sum (range (order n p+1)) (fun l z => (-1:ℝ)^l * F l z)
    (fun l hl => contDiffAt_const.mul (hs l hl))) ?_
  apply sum_le_sum
  intro l hl
  rw [sign _ (hs l hl)]
  exact sum _ _ (hI l hl)

theorem rank_segment_cost (eq : scatterAt Y x₀ = gram D)
    (ctrl : Tilt.Central n D q η T t) (sb : SegmentBlocks Y D x₀ q t H)
    (pay : BlockSum D q t H wt C) (ha : 0 ≤ a) (hw : a * wt.w r ≤ 1) :
    (frame q (marking covar r a) (marking_nn covar r ha)).cost
      (x₀,level Y q t x₀) 4 true (rawRank Y) ≤ C := by
  let d := frame q (marking covar r a) (marking_nn covar r ha)
  let z := ((0 : Arr p),cut n D q t)
  have cp := ctrl.gate.qp.trans ctrl.interior
  rw [level_eq eq,← center_cost]
  refine le_trans (centered_triangular eq ctrl cp (d.cost z 4 true)
    (fun _ h l => d.cost_sign z h l 4 true) (fun S F h => d.cost_sum z S F h 4 true))
    (le_trans ?_ (pay r a ha hw))
  apply sum_le_sum
  intro l hl
  apply sum_le_sum
  intro I hi
  exact sb r a ha I ((mem_powersetCard.mp hi).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hl)))

theorem rank_center_horizontal (eq : scatterAt Y 0 = gram D)
    (ctrl : Tilt.Central n D q η T t) (cb : CenterBlocks Y D q t H)
    (pay : BlockSum D q t H wt C) (ha : 0 ≤ a) (hw : a * wt.w r ≤ 1)
    (hk : k ≤ 2) :
    Dsize n p * markedHorizontal (frame q (marking covar r a) (marking_nn covar r ha))
      (0,level Y q t 0) k (rawRank Y) ≤ C*q^2 := by
  let d := frame q (marking covar r a) (marking_nn covar r ha)
  let z := ((0 : Arr p),cut n D q t)
  have cp := ctrl.gate.qp.trans ctrl.interior
  have dp : 0 ≤ Dsize n p := zero_le_one.trans size_lb
  have he : rawRank Y = centeredRank Y 0 := by funext y; simp [rawRank,centeredRank]
  rw [level_eq eq,he]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((horizontal_mono d z hk _).trans (centered_triangular eq ctrl cp (markedHorizontal d z 2)
      (fun _ h l => horizontal_sign d z h l 2) (fun S F h => horizontal_sum d z S F h 2))) dp)
    (le_trans ?_ (mul_le_mul_of_nonneg_right (pay r a ha hw) (sq_nonneg q)))
  simp only [mul_sum,sum_mul]
  apply sum_le_sum
  intro l hl
  apply sum_le_sum
  intro I hi
  exact cb r a ha I ((mem_powersetCard.mp hi).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hl)))

end HD44.Six.Counts.SparseRank.TrialPoly
