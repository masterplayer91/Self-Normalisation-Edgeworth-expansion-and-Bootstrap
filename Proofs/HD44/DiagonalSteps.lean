import HD44.JetIntegrability
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq likelihood translated_mass)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Steps
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {x : E}

lemma radial (v w : E) (g : ℝ → ℝ) (rep : ∀ s t : ℝ, f (s • v + t • w) = g (s^2+t^2))
    (r : ℝ) :
    step [v,v,w,w] f r ((-r) • v + (-r) • w) / 8 =
      (2*(r^2)^2)⁻¹ * (g (2*r^2) - 2*g (r^2) + g 0) := by
  have ew (s : ℝ) :
      step [w,w] f r (s • v + (-r) • w) =
      (2*g (s^2 + r^2) - 2*g (s^2))/r^2 := by
    rw [two,rep,rep,neg_sq]
    have sev := rep s 0
    simp only [zero_smul,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at sev
    rw [sev]
    ring
  have eq : [v,v,w,w] = [v,v] ++ [w,w] := rfl
  rw [eq,append,add_comm ((-r) • v),two,add_comm ((-r) • w),ew,
    add_comm ((-r) • w),ew]
  have ez := ew 0
  simp only [zero_smul,zero_add,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at ez
  rw [ez,neg_sq, ← two_mul]
  by_cases hr : r = 0
  · simp [hr]
  field_simp
  ring

lemma radial_limit (hf : ContDiffAt ℝ ∞ f 0) (v w : E) (g : ℝ → ℝ)
    (rep : ∀ s t : ℝ, f (s • v + t • w) = g (s^2+t^2)) :
    Tendsto (fun k => (2*(mesh k)^2)⁻¹ * (g (2*mesh k) - 2*g (mesh k) + g 0)) atTop
      (𝓝 (jet [v,v,w,w] f 0 / 8)) := by
  let r := fun k => √(mesh k)
  have rp (k) : 0 < r k := Real.sqrt_pos.mpr (mesh_pos k)
  have hr : Tendsto r atTop (𝓝 0) := by simpa [r] using mesh_zero.sqrt
  have e : Tendsto (fun k => (-(r k)) • v + (-(r k)) • w) atTop (𝓝 (0:E)) := by
    simpa using (hr.neg.smul_const v).add (hr.neg.smul_const w)
  refine ((general_limit hf [v,v,w,w] e hr rp).div_const 8).congr (fun k => ?_)
  simp only [radial v w g rep,r,Real.sq_sqrt (mesh_pos k).le]

end Steps

end HD44.Six.Counts.SparseRank
