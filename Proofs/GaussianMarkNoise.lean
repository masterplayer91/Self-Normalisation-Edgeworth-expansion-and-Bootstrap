import MarkedNoise
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.GaussianMarkNoise
open Occupancy MarkedNoise
theorem bad {n:ℕ}{t:ℝ}(tp:0<t):
 (gaussianColumn n).real {g|¬good g t}≤2*n/t:=by
 let μ:=gaussianColumn n
 let U:=fun g:Fin n→ℝ=>(∑i,g i)^2
 let V:=@energy n
 have mom:Integrable U μ ∧ (∫g,U g ∂μ)=(n:ℝ):=by
   constructor
   · simpa [U,μ,aff] using square_integrable (n:=n) 0 (fun _=>1)
   · simpa [U,μ,aff,var] using (moments (n:=n) 0 (fun _=>1)).2
 have point(i:Fin n):Integrable (fun g:Fin n→ℝ=>(g i)^2) μ ∧ (∫g,(g i)^2 ∂μ)=1:=by
   constructor
   · simpa [aff,μ,ite_mul] using square_integrable (n:=n) 0 (fun j=>if j=i then 1 else 0)
   · simpa [aff,μ,var,ite_mul] using (moments (n:=n) 0 (fun j=>if j=i then 1 else 0)).2
 have vm:Integrable V μ:=integrable_finset_sum _ (fun i _=>(point i).1)
 have vmass:(∫g,V g ∂μ)=(n:ℝ):=by dsimp [V,energy];rw [integral_finset_sum _ (fun i _=>(point i).1)];simp [fun i=>(point i).2]
 let f:=fun g=>U g+V g
 have pos:∀g,0≤V g:=fun _=>sum_nonneg fun _ _=>sq_nonneg _
 have bound:=mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=f) (Filter.Eventually.of_forall fun g=>add_nonneg (sq_nonneg _) (pos g)) (mom.1.add vm) t
 rw [show (∫g,f g ∂μ)=2*n by dsimp [f];rw [integral_add mom.1 vm,mom.2,vmass];ring] at bound
 have inc:{g:Fin n→ℝ|¬good g t}⊆{g|t≤f g}:=by
   intro g h;change ¬(U g≤t ∧ V g≤t) at h
   change t≤U g+V g
   push_neg at h
   by_cases u:U g≤t
   · linarith [h u,show 0≤U g from sq_nonneg _]
   · linarith [pos g]
 exact (measureReal_mono inc).trans ((le_div_iff₀ tp).mpr (by linarith only [bound,mul_comm t (μ.real {g|t≤f g})]))
end SelfNormalized.GaussianMarkNoise
#print axioms SelfNormalized.GaussianMarkNoise.bad
