import HD44.ProbeContinuity
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

set_option linter.unusedSectionVars false

variable {D : Rows m p} {R₀ : Rows k p}

theorem norm_gram (D : Rows m p) (j : Fin p) :
    columnNorm D j = √(gram D j j) := by simp [columnNorm,gram,sq]

theorem law_gram (h : gram D = gram R₀) (S : Set (Vec p)) (sm : MeasurableSet S) :
    (stdPi (Fin m)).real {z | (fun j => ∑ i,z i * D i j) ∈ S} =
    (stdPi (Fin k)).real {z | (fun j => ∑ i,z i * R₀ i j) ∈ S} := by
  let A : Fin p → Fin m → ℝ := fun j i => D i j
  let B : Fin p → Fin k → ℝ := fun j i => R₀ i j
  let g := EuclideanSpace.equiv (Fin p) ℝ
  have ma := sm.preimage g.continuous.measurable
  have eq := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin p)) => μ.real (g ⁻¹' S))
    (same_block_law A B (fun i j => congrFun (congrFun h i) j))
  dsimp only at eq
  rw [map_measureReal_apply (project_meas _) ma,map_measureReal_apply (project_meas _) ma] at eq
  have e {l : ℕ} (X : Rows l p) :
      (project (fun j i => X i j)) ⁻¹' (g ⁻¹' S) =
        {z | (fun j => ∑ i,z i * X i j) ∈ S} := by
    ext z
    change (fun j => ∑ i, X i j * z i) ∈ S ↔ _
    simp only [Set.mem_setOf_eq,mul_comm]
  unfold A B at eq
  rwa [e D,e R₀] at eq

theorem hits_gram (h : gram D = gram R₀) (u : ℝ) : hits D u = hits R₀ u := by
  funext I
  let S := {v : Vec p | ∀ j ∈ I, u < |v j / columnNorm R₀ j|}
  have sm : MeasurableSet S := by
    unfold S;simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const ((measurable_pi_apply j).div_const _).abs
  have eq (j) : columnNorm D j = columnNorm R₀ j := by rw [norm_gram,h,norm_gram]
  simp only [hits,linCol,eq]
  exact law_gram h S sm

theorem cut_gram (h : gram D = gram R₀) (q a : ℝ) :
    cut n D q a = cut n R₀ q a := by
  simp only [cut,crosses,cdfAt,hits_gram h]

theorem probe_zero (sy : safe D) (x y : Vec p) :
    probe n q a D x y 0 0 = diagonal n D q a := by
  have eq : gram (extendRows D x y 0 0) = gram D := by
    funext i j;simp [extended_gram]
  funext I
  unfold probe diagonal hits
  rw [cut_gram eq]
  have cn (j) : 0 < columnNorm D j :=
    lt_of_le_of_ne (sqrt_nonneg _) (sy j).symm
  have ec (j) : columnNorm (extendRows D x y 0 0) j = columnNorm D j := by
    rw [norm_gram,eq,norm_gram]
  congr 1
  ext z
  simp only [Set.mem_setOf_eq,ec,zero_mul,add_zero,linCol,abs_div,
    abs_of_pos (cn _),lt_div_iff₀ (cn _)]

theorem probe_even [NeZero m] (D : Rows m p) (x y : Vec p) (s t : ℝ) :
    probe n q a D x y (-s) (-t) = probe n q a D x y s t := by
  have eq : gram (extendRows D x y (-s) (-t)) = gram (extendRows D x y s t) := by
    funext i j;simp only [extended_gram,neg_sq]
  have ec (j) : columnNorm (extendRows D x y (-s) (-t)) j = columnNorm (extendRows D x y s t) j := by
    rw [norm_gram,eq,norm_gram]
  funext I
  unfold probe
  simp only [cut_gram eq,ec]
  let b := fun j => cut n (extendRows D x y s t) q a * columnNorm (extendRows D x y s t) j
  let S := {z : Vec m | ∀ j ∈ I,b j < |(∑ i,z i * D i j)+ -s*x j+ -t*y j|}
  have sm : MeasurableSet S := by
    unfold S;simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (by fun_prop)
  have g := reflect (p:=m)
  have v := map_measureReal_apply (μ:=freq m) g.measurable sm
  rw [g.map_eq] at v
  change (freq m).real S = (freq m).real _
  rw [v]
  congr 1
  ext z
  simp only [Set.mem_preimage,S,b,Set.mem_setOf_eq,Pi.neg_apply,neg_mul,sum_neg_distrib,
    ←neg_add,abs_neg]

end SparseRank
end Counts
end HD44.Six
