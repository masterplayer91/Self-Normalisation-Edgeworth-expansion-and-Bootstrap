import SelfNormalized.Section829BoxBand
import SelfNormalized.Section829Mark
import SelfNormalized.Section829Field
import SelfNormalized.Section829PointPlus

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)
open SelfNormalized.CubeDensityChart
set_option maxHeartbeats 1500000
variable {n p m k i : ℕ} {b ρ c M a t u s U B L d r H T η V κ D F A J : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n]
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ} {d₀:Rows n p}

theorem make_field (cor:Correlation (correl P) κ U) (kp:0<κ)
    (dp:0<D) (ds:4*D≤1/2) (sm:36*(p:ℝ)*(4*D)≤κ/2)
    (ep:0<η) (chart:BoxChart (correl P) (η/2) (4*D) L)
    (hd:d₀∉badScatter P n D) (cut:∀v,2*D<‖v‖→χ v=0)
    (cb:∀v,χ v∈Icc (0:ℝ) 1) (cl:∀v t,|χ v-χ t|≤A*‖v-t‖) (an:0≤A)
    (fn:0≤F) (q:KernelLaw n T w K)
    (nn:2≤(n:ℝ)) (large:1+(p:ℝ)*8≤n) (budget:boxPrice p (L+1)*(1+A+F)≤(n:ℝ)^16)
    (le:1/(n:ℝ)^2≤(η/2)/(16*p)):
    Field w χ d₀ η L F:=by
  have near:‖scatterEntry (normalizedRows d₀)-correl P‖≤D:=
    (show ‖scatterEntry (normalizedRows d₀)-correl P‖≤D/3 from not_not.mp hd).trans (by linarith)
  have loc(x)(nz:χ (shift d₀ x)≠0):‖shift d₀ x‖≤3*D:=
    le_trans (le_of_not_gt (fun h=>nz (cut _ h))) (by linarith)
  refine ⟨chart.pos,fn,nn,ep,?_,fun x nz=>chart.path (half_pos ep) near (loc x nz),?_,?_⟩
  · intro z x
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cb _).1]
    exact mul_le_one₀ (cb _).2 (norm_nonneg _) (q.bd z)
  · intro x nz t ht j
    exact le.trans (chart.range _ (boxArg_mem near (loc x nz) ht) ((linearEquiv p).symm j)).1
  intro v fc fl s sh
  exact shifted_band cor kp dp ds sm chart hd cut cb cl an fc fl fn q large budget le sh

#print axioms make_field

end SelfNormalized.TwoRunBounds.Pop
end
