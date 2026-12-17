import HD44.RLiftDef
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

variable {b c u s : ℝ} {J : Finset (Fin p)} {L : Fin k → Fin p → Params p}
namespace Sector
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


theorem step_linear (F : E → Vec p) (A : Vec p →L[ℝ] Vec m) (vs : List E) (h : ℝ) (x : E) :
    (fun i => step vs (fun y => A (F y) i) h x) =
      A (fun j => step vs (fun y => F y j) h x) := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    let T (x : E) := fun j => step vs (fun y => F y j) h x
    let U (x : E) := fun i => step vs (fun y => A (F y) i) h x
    have a : (fun i => step (v::vs) (fun y => A (F y) i) h x) =
        h⁻¹ • (U (x+h • v) - U x) := by
      funext i
      simp only [U,step,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,div_eq_inv_mul]
    have d : (fun j => step (v::vs) (fun y => F y j) h x) =
        h⁻¹ • (T (x+h • v) - T x) := by
      funext i
      simp only [T,step,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,div_eq_inv_mul]
    have e (x) : U x = A (T x) := ih x
    rw [a,d,map_smul,map_sub,e,e]

theorem jet_linear {F : E → Vec p} {x : E} (hf : ContDiffAt ℝ ∞ F x)
    (A : Vec p →L[ℝ] Vec m) (vs : List E) :
    (fun i => jet vs (fun y => A (F y) i) x) = A (fun j => jet vs (fun y => F y j) x) := by
  have tc := tendsto_const_nhds (x:=x) (f:=atTop (α:=ℕ))
  have e : Tendsto (fun l j => step vs (fun y => F y j) (mesh l) x)
      atTop (𝓝 (fun j => jet vs (fun y => F y j) x)) :=
    tendsto_pi_nhds.mpr (fun j => Steps.limit (contDiffAt_pi.mp hf j) vs tc)
  have g : ContDiffAt ℝ ∞ (fun y => A (F y)) x := A.contDiff.contDiffAt.comp x hf
  have f : Tendsto (fun l i => step vs (fun y => A (F y) i) (mesh l) x)
      atTop (𝓝 (fun i => jet vs (fun y => A (F y) i) x)) :=
    tendsto_pi_nhds.mpr (fun i => Steps.limit (contDiffAt_pi.mp g i) vs tc)
  have u := A.continuous.continuousAt.tendsto.comp e
  exact tendsto_nhds_unique f (u.congr' (Eventually.of_forall fun l =>
    (step_linear F A vs (mesh l) x).symm))

theorem step_aff (f g : E → ℝ) (x : E) (a b h : ℝ) (vs : List E) (ne : vs ≠ []) :
    step vs (fun y => f y + a*(b-g y)) h x =
      step vs f h x - a*step vs g h x := by
  induction vs generalizing x with
  | nil => contradiction
  | cons v vs ih =>
    by_cases hp : vs = []
    · subst vs; simp only [step]; ring
    · rw [step,step,step,ih _ hp,ih _ hp]; ring

theorem jet_aff {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (a b : ℝ) (vs : List E) (ne : vs ≠ []) :
    jet vs (fun y => f y + a*(b-g y)) x =
      jet vs f x - a*jet vs g x := by
  have tc := tendsto_const_nhds (x:=x) (f:=atTop (α:=ℕ))
  have l := Steps.limit (hf.add ((contDiffAt_const (c:=a)).mul
    ((contDiffAt_const (c:=b)).sub hg))) vs tc
  have r := (Steps.limit hf vs tc).sub ((Steps.limit hg vs tc).const_mul a)
  simp_rw [step_aff f g x a b _ vs ne] at l
  exact tendsto_nhds_unique l r

theorem step_finite {ι : Type} (S : Finset ι) (f : ι → E → ℝ) (vs : List E) (h : ℝ) (x : E) :
    step vs (fun y => ∑ i ∈ S,f i y) h x =
      ∑ i ∈ S,step vs (f i) h x := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih => simp only [step,ih,←sum_sub_distrib,Finset.sum_div]

theorem jet_finite {ι : Type} (S : Finset ι) (f : ι → E → ℝ) {x : E}
    (h : ∀ i ∈ S,ContDiffAt ℝ ∞ (f i) x) (vs : List E) :
    jet vs (fun y => ∑ i ∈ S,f i y) x =
      ∑ i ∈ S,jet vs (f i) x := by
  have tc := tendsto_const_nhds (x:=x) (f:=atTop (α:=ℕ))
  have l := Steps.limit (ContDiffAt.sum h) vs tc
  have r := tendsto_finset_sum (s:=S) (fun i hi => Steps.limit (h i hi) vs tc)
  simp_rw [step_finite] at l
  exact tendsto_nhds_unique l r

end Sector
end HD44.Six.Counts.SparseRank.Tilt.Jet
