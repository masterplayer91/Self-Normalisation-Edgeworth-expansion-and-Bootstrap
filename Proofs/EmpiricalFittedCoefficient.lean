import EmpiricalCenteredStars
import VStatisticBias
open MeasureTheory Set Finset Real Function
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments EmpiricalMomentBias

private theorem index_bias_positive {E:Type*}[MeasurableSpace E] {k n:ℕ} (hk:0<k) (hn:0<n)
    (μ:Measure E)[IsProbabilityMeasure μ] (K:(Fin k→E)→ℝ) (km:Measurable K)
    {B:ℝ}(B0:0≤B)(ex:∀i:Fin k→Fin n,
      |(∫x:Fin n→E,K (fun j=>x (i j)) ∂Measure.pi (fun _=>μ))-
       (∫y:Fin k→E,K y ∂Measure.pi (fun _=>μ))|≤B):
    |biased k n (fun i=>∫x:Fin n→E,K (fun j=>x (i j)) ∂Measure.pi (fun _=>μ))-
     (∫y:Fin k→E,K y ∂Measure.pi (fun _=>μ))|≤(k:ℝ)^2*B/(n:ℝ):=by
  cases k with
  | zero=>omega
  | succ m=>simpa only [Nat.cast_succ] using index_bias_rate m n hn μ K km B0 ex

/-- Bias of genuine products of empirical centered moments, to degree six.
The group map specifies which coordinate differences enter the same tensor.
Use four leaves/one center or six leaves/two centers for the two tensor types
in the order-two coefficient of Theorem 3.4. -/
theorem fitted_product_bias {n p s d:ℕ}(hn:0<n)(dp:0<d)(d6:d≤6)(g:Fin d→Fin s)(c:Fin d→Fin p)
    (P:RowLaw p){M:ℝ}(M0:0≤M)(mom:momentBound P 6 M):
    let μ:Measure (Vec p):=P
    let obs:=fun x:Rows n p=>∏l:Fin s, ((∑i:Fin n,∏v:Fin d with g v=l,centered x i (c v))/(n:ℝ))
    let pop:=∏l:Fin s,∫u:Vec p,∏v:Fin d with g v=l,(u (c v)-∫z:Vec p,z (c v) ∂μ) ∂μ
    |(∫x,obs x ∂Measure.pi (fun _=>μ))-pop|
      ≤((s+d:ℕ):ℝ)^2*(2*(2:ℝ)^d*(1+((s+d:ℕ):ℝ)*p*M))/(n:ℝ):=by
  classical
  intro μ obs pop
  haveI:IsProbabilityMeasure μ:=P.2
  let k:=s+d
  let U:=(2:ℝ)^d*(1+(k:ℝ)*p*M)
  have U0:0≤U:=by dsimp only [U];positivity
  let K:=star g c
  have km:Measurable K:=measurable_differenceKernel _ _ _
  have term(m:ℕ)(i:Fin k→Fin m):
      Integrable (fun x:Fin m→Vec p=>K (fun j=>x (i j))) (Measure.pi (fun _=>μ)) ∧
      |∫x:Fin m→Vec p,K (fun j=>x (i j)) ∂Measure.pi (fun _=>μ)|≤U:=
    integrated_kernel _ _ c dp d6 P mom i
  have plain: |∫y:Fin k→Vec p,K y ∂Measure.pi (fun _=>μ)|≤U:=(term k (fun i=>i)).2
  have bnd (i:Fin k→Fin n):
      |(∫x:Fin n→Vec p,K (fun j=>x (i j)) ∂Measure.pi (fun _=>μ))-
       (∫y:Fin k→Vec p,K y ∂Measure.pi (fun _=>μ))|≤2*U:=by
    exact (abs_sub ..).trans (by linarith only [(term n i).2,plain])
  have bb:=index_bias_positive (k:=k) (by dsimp [k];omega) hn μ K km (show 0≤2*U by positivity) bnd
  have ip:(∫x:Rows n p,obs x ∂Measure.pi (fun _=>μ))=
    biased k n (fun i=>∫x:Rows n p,K (fun j=>x (i j)) ∂Measure.pi (fun _=>μ)):=by
    have e(x):obs x=biased k n (fun i=>K (fun j=>x (i j))):=(finite_star hn g c x).symm
    simp_rw [e]
    dsimp only [biased]
    rw [integral_div,integral_finset_sum _ (fun i _=>(term n i).1)]
  have popEq:(∫y:Fin k→Vec p,K y ∂Measure.pi (fun _=>μ))=pop:=integrated_star g c dp d6 P mom
  rw [ip,←popEq]
  exact bb.trans_eq (by dsimp [k,U];ring)

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.fitted_product_bias
