import HD44.GaussianRelative
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet.Score
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Winner (dot freq likelihood translated_mass)
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)}
variable {l t q η T α M κ K c b B C A H : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f g : V → ℝ} {x : V} {vs : List V}
variable {θ : V → Directions m} {z : Space m} {S : Set (Vec m)}

theorem jlin {ι : Type} [Fintype ι] (w : ι → ℝ) (F : ι → V → ℝ)
    (sm : ∀ i, ContDiffAt ℝ ∞ (F i) x) (vs : List V) :
    jet vs (fun y => ∑ i, w i * F i y) x = ∑ i, w i * jet vs (F i) x := by
  have a := Steps.limit (ContDiffAt.sum (s:=univ) (f:=fun i y => w i * F i y)
    (fun i _ => contDiffAt_const.mul (sm i))) vs (tendsto_const_nhds (x:=x))
  have b := tendsto_finset_sum (s:=univ) fun i _ =>
    (Steps.limit (sm i) vs (tendsto_const_nhds (x:=x))).const_mul (w i)
  simp_rw [step_sum] at a
  exact tendsto_nhds_unique a b

theorem jsum {ι : Type} [Fintype ι] (F : ι → V → ℝ)
    (sm : ∀ i, ContDiffAt ℝ ∞ (F i) x) (vs : List V) :
    jet vs (fun y => ∑ i, F i y) x = ∑ i,jet vs (F i) x := by
  simpa only [one_mul] using jlin (fun _ => 1) F sm vs

theorem jtwo (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (r s : ℝ) (vs : List V) :
    jet vs (fun y => r*f y + s*g y) x = r * jet vs f x + s * jet vs g x := by
  have sm : ∀ i : Bool, ContDiffAt ℝ ∞ (if i then f else g) x := by
    intro i;cases i <;> simp [hf,hg]
  simpa [Fintype.sum_bool] using jlin (fun i : Bool => if i then r else s)
    (fun i => if i then f else g) sm vs

theorem jadd (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (vs : List V) :
    jet vs (f+g) x = jet vs f x + jet vs g x := by
  simpa only [one_mul,Pi.add_def] using jtwo hf hg 1 1 vs

theorem jproduct (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (bd : ∀ us ws : List V, us.Sublist vs → ws.Sublist vs →
      |jet us f x * jet ws g x| ≤ A) :
    |jet vs (f*g) x| ≤ 2^vs.length * A := by
  induction vs generalizing f g with
  | nil => simpa using bd [] [] (.refl _) (.refl _)
  | cons v vs ih =>
    have a := smooth_along hf v
    have b := smooth_along hg v
    rw [jet,jet_near (Frame.along_prod x hf hg v),jadd (f:=along v f * g) (g:=f * along v g) (a.mul hg) (hf.mul b)]
    refine (abs_add_le _ _).trans ((add_le_add
      (ih a hg (fun us ws l r => bd (v::us) ws (l.cons₂ v) (r.cons v)))
      (ih hf b (fun us ws l r => bd us (v::ws) (l.cons v) (r.cons₂ v)))).trans_eq ?_)
    rw [List.length_cons,pow_succ];ring

end HD44.Six.Counts.SparseRank.Tilt.Jet.Score
