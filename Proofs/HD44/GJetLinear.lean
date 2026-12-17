import HD44.KernelTarget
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {u : E}

theorem step_sum {ι : Type} [Fintype ι] (r : ι → ℝ) (F : ι → E → ℝ)
    (vs : List E) (h : ℝ) (a : E) :
    step vs (fun y => ∑ i,r i * F i y) h a =
      ∑ i,r i * step vs (F i) h a := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih =>
    simp only [step,ih,← sum_sub_distrib,Finset.sum_div]
    apply sum_congr rfl
    intro i hi
    ring

theorem cons_sum {ι : Type} [Fintype ι] (hf : ContDiffAt ℝ ∞ f u)
    (r : ι → ℝ) (v : ι → E) (vs : List E) :
    jet ((∑ i,r i • v i)::vs) f u = ∑ i,r i * jet (v i::vs) f u := by
  have a := Steps.limit (smooth_along hf (∑ i,r i • v i)) vs
    (tendsto_const_nhds (x:=u))
  have b := tendsto_finset_sum (s:=univ) fun i _ =>
    (Steps.limit (smooth_along hf (v i)) vs (tendsto_const_nhds (x:=u))).const_mul (r i)
  have eq : along (∑ i,r i • v i) f = fun y => ∑ i,r i * along (v i) f y := by
    funext y
    simp [along,map_sum]
  rw [eq] at a
  simp_rw [step_sum] at a
  rw [jet,eq]
  exact tendsto_nhds_unique a b

/-- Exact directional expansion in independent labels, including repeated indices. -/
theorem expand (hf : ContDiffAt ℝ ∞ f u)
    (r : Fin k → Vec p) (v : Fin k → Fin p → E) :
    jet (List.ofFn fun i => ∑ j,r i j • v i j) f u =
      ∑ t : Fin k → Fin p, (∏ i,r i (t i)) * jet (List.ofFn fun i => v i (t i)) f u := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    let e := Fin.consEquiv (n:=k) (fun _ => Fin p)
    rw [List.ofFn_succ,cons_sum hf,← e.sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    rw [jet,ih (smooth_along hf (v 0 j)) (fun i => r i.succ) (fun i => v i.succ),mul_sum]
    apply sum_congr rfl
    intro t _
    rw [Fin.prod_univ_succ,List.ofFn_succ]
    simp [e,Fin.consEquiv,jet,mul_assoc]

end HD44.Six.Counts.SparseRank.Tilt.Jet
