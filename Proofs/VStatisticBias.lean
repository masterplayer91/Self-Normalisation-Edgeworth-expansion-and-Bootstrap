import IndexBias
import CollisionCount
open MeasureTheory Finset
noncomputable section
namespace SelfNormalized.EmpiricalMomentBias
variable {E:Type*}[MeasurableSpace E]

/-- An exact-moment bias bound for a plug-in V statistic with unbounded kernel.
Only integrated first moments of the kernel under each collision pattern enter. -/
theorem index_bias_rate (k n:ℕ)(hn:0<n)(μ:Measure E)[IsProbabilityMeasure μ]
    (K:(Fin (k+1)→E)→ℝ) (Km:Measurable K) {B:ℝ}(B0:0≤B)
    (expense:∀i:Fin (k+1)→Fin n,
      |(∫x:Fin n→E,K (fun j=>x (i j)) ∂Measure.pi (fun _=>μ))-
       (∫y:Fin (k+1)→E,K y ∂Measure.pi (fun _=>μ))|≤B):
    |biased (k+1) n (fun i=>∫x:Fin n→E,K (fun j=>x (i j)) ∂Measure.pi (fun _=>μ))-
     (∫y:Fin (k+1)→E,K y ∂Measure.pi (fun _=>μ))|≤((k:ℝ)+1)^2*B/(n:ℝ):=by
  classical
  apply (collision_bias hn μ K Km B expense).trans
  let b:=univ.filter (fun f:Fin (k+1)→Fin n=>¬Function.Injective f)
  have count:(b.card:ℝ)≤((k:ℝ)+1)^2*(n:ℝ)^k:=by exact_mod_cast collision_count n k
  have np:0<(n:ℝ):=by exact_mod_cast hn
  calc _≤(((k:ℝ)+1)^2*(n:ℝ)^k)*B/(n:ℝ)^(k+1):=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right count B0) (by positivity)
       _=_:=by rw [pow_succ];field_simp;ring
end SelfNormalized.EmpiricalMomentBias
#print axioms SelfNormalized.EmpiricalMomentBias.index_bias_rate
