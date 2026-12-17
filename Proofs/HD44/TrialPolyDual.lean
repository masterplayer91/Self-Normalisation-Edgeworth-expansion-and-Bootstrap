import HD44.TrialPolyGraph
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

def marking (γ : ι → Slot p) (k : Fin p) (a : ℝ) (i : ι) :=
  a * ∑ r, if (γ i).lab r = k then (1:ℝ) else 0

theorem marking_nn (γ : ι → Slot p) (k : Fin p) {a : ℝ} (ha : 0 ≤ a) (i : ι) :
    0 ≤ marking γ k a i :=
  mul_nonneg ha (sum_nonneg fun _ _ => by split <;> norm_num)

theorem cost_of_prices {γ : ι → Slot p} {c : (Fin 4 → ι) → ℝ} (cn : ∀ u,0 ≤ c u)
    (bd : ∀ k : Fin p,∀ a : ℝ,0 ≤ a → a * (wt.w k + if k=j then 1 else 0) ≤ 1 →
      ∑ u,toll (marking γ k a) u * c u ≤ S) :
    (∑ u,c u) ≤ S ∧ ∀ k, (∑ u,c u * countLab (tuple γ u) k) ≤
      S * (wt.w k + if k=j then 1 else 0) := by
  have mass : ∑ u,c u ≤ S := by
    simpa [toll,marking] using bd j 0 le_rfl (by simp)
  refine ⟨mass,fun k => dual_scalar ?_ ((sum_nonneg fun _ _ => cn _).trans mass) ?_⟩
  · exact add_nonneg (wt.nn k) (by split <;> norm_num)
  intro a ha hu
  refine le_trans ?_ (bd k a ha hu)
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  rw [mul_left_comm,mul_comm (c u)]
  apply mul_le_mul_of_nonneg_right _ (cn u)
  simp only [countLab,tuple,Function.comp_apply,toll,marking,mul_sum]
  exact le_add_of_nonneg_left zero_le_one

theorem entry_cost {γ : ι → Slot p} {g : (ι → ℝ) → ℝ} (qp : 0 < q)
    (bd : ∀ k : Fin p,∀ a : ℝ,0 ≤ a → a * (wt.w k + if k=j then 1 else 0) ≤ 1 →
      q * (∑ u : Fin 4 → ι, toll (marking γ k a) u * |entryD g z 4 u|) ≤ S) :
    ∃ W : Cost γ wt j S, ∀ u,q*|entryD g z 4 u| ≤ W.w u := by
  have h := cost_of_prices (γ:=γ) (wt:=wt) (j:=j) (S:=S)
    (c:=fun u => q*|entryD g z 4 u|) (fun u => mul_nonneg qp.le (abs_nonneg _))
    (fun k a ha hu => by simpa only [mul_sum,mul_left_comm q] using bd k a ha hu)
  exact ⟨⟨_,fun _ => mul_nonneg qp.le (abs_nonneg _),h.1,h.2⟩,fun _ => le_rfl⟩

end HD44.Six.Counts.SparseRank.TrialPoly
