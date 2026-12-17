import HD44.RLevelAxes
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
variable {m n p k : ℕ} {D : Rows m p} {j : Fin p}
variable {c q s u C N : ℝ} {L : Fin k → Fin p → Params p}

namespace Level
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → ℝ} {z : E} {vs : List E} {P : E → Prop} {U V : ℝ}

theorem add (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (vs : List E) :
    jet vs (f+g) z = jet vs f z + jet vs g z := by
  induction vs generalizing f g with
  | nil => rfl
  | cons v vs ih =>
    have a : along v (f+g) =ᶠ[𝓝 z] along v f + along v g := by
      filter_upwards [diff_near hf,diff_near hg] with x h k
      change fderiv ℝ (fun y => f y + g y) x v = _
      rw [fderiv_add h k]
      rfl
    rw [jet,jet_near a,ih (smooth_along hf v) (smooth_along hg v),jet,jet]

theorem prod (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (v : E) (vs : List E) :
    jet (v::vs) (f*g) z = jet vs (along v f*g) z + jet vs (f*along v g) z := by
  rw [jet,jet_near (Frame.along_prod z hf hg v)]
  exact add ((smooth_along hf v).mul hg) (hf.mul (smooth_along hg v)) vs

theorem prod_residual (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z)
    (un : 0 ≤ U) (vn : 0 ≤ V) (ne : vs ≠ []) (good : ∀ a ∈ vs, P a)
    (bf : ∀ ws : List E, ws ≠ [] → ws.length < vs.length → (∀ a ∈ ws, P a) → |jet ws f z| ≤ U)
    (bg : ∀ ws : List E, ws ≠ [] → ws.length < vs.length → (∀ a ∈ ws, P a) → |jet ws g z| ≤ V) :
    |jet vs (f*g) z - jet vs f z * g z - f z * jet vs g z| ≤ 4^vs.length * (U*V) := by
  induction vs generalizing f g with
  | nil => contradiction
  | cons v vs ih =>
    rw [prod hf hg,jet,jet]
    by_cases b : vs = []
    · subst vs
      simp only [jet,Pi.mul_apply,add_sub_cancel_left,sub_self,abs_zero]
      positivity
    have h0 : P v := good v List.mem_cons_self
    have hvs : ∀ a ∈ vs,P a := fun a ha => good a (List.mem_cons_of_mem _ ha)
    have hv : [v].length < (v::vs).length := by simp [List.length_pos_of_ne_nil b]
    have vgood : ∀ a ∈ [v],P a := by simpa using h0
    have a₁ := ih (smooth_along hf v) hg b hvs
      (fun ws _ wlen h => bf (v::ws) (by simp) (by simpa using wlen)
        (List.forall_mem_cons.mpr ⟨h0,h⟩))
      (fun ws wne wlen => bg ws wne (by simp;omega))
    have a₂ := ih hf (smooth_along hg v) b hvs
      (fun ws wne wlen => bf ws wne (by simp;omega))
      (fun ws _ wlen h => bg (v::ws) (by simp) (by simpa using wlen)
        (List.forall_mem_cons.mpr ⟨h0,h⟩))
    have sub : vs.length < (v::vs).length := by simp
    have m₁ : |along v f z * jet vs g z| ≤ U*V := by
      rw [abs_mul]
      exact mul_le_mul (bf [v] (by simp) hv vgood) (bg vs b sub hvs) (abs_nonneg _) un
    have m₂ : |jet vs f z * along v g z| ≤ U*V := by
      rw [abs_mul]
      exact mul_le_mul (bf vs b sub hvs) (bg [v] (by simp) hv vgood) (abs_nonneg _) un
    have p := le_mul_of_one_le_left (mul_nonneg un vn) (one_le_pow₀
      (by norm_num : (1:ℝ) ≤ 4) (n:=vs.length))
    rw [List.length_cons,pow_succ]
    exact abs_le.mpr ⟨by linarith only [p,(abs_le.mp a₁).1,(abs_le.mp a₂).1,
      (abs_le.mp m₁).1,(abs_le.mp m₂).1],by linarith only
      [p,(abs_le.mp a₁).2,(abs_le.mp a₂).2,(abs_le.mp m₁).2,(abs_le.mp m₂).2]⟩

end Level

end HD44.Six.Counts.SparseRank.Tilt.Jet
