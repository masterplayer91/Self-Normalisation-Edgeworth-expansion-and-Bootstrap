import NoGapReservoir
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification
theorem means_root_cost (m:ℕ){U δ:ℝ}(up:0<U)(dp:0<δ):
    ∃C:ℝ,0<C ∧ ∀n:ℕ,1≤n→meansCost n m δ U≤C*(sqrt (n:ℝ))⁻¹:=by
  let a:=(δ/U)^2/64
  have ap:0<a:=by dsimp [a];positivity
  let C:=1+4*m/a
  have cp:0<C:=by dsimp [C];positivity
  refine ⟨C,cp,?_⟩
  intro n hn
  have n1:(1:ℝ)≤n:=by exact_mod_cast hn
  have np:0<(n:ℝ):=by linarith
  have ns:0<sqrt (n:ℝ):=sqrt_pos.mpr np
  have sf:sqrt (n:ℝ)≤n:=by nlinarith only [sq_sqrt np.le,mul_le_mul_of_nonneg_right n1 np.le,sq_nonneg (sqrt (n:ℝ)-(n:ℝ)),sq_nonneg (sqrt (n:ℝ)-1),ns,np]
  have cost:exp (-(n:ℝ)*a)≤(n*a)⁻¹:=by
    rw [neg_mul,Real.exp_neg,inv_le_inv₀ (by positivity) (by positivity)]
    linarith only [Real.add_one_le_exp ((n:ℝ)*a)]
  have eq:meansCost n m δ U=(4*(m:ℝ))*exp (-(n:ℝ)*a):=by dsimp [meansCost,a];ring_nf
  rw [eq]
  calc _≤(4*(m:ℝ))*(n*a)⁻¹:=mul_le_mul_of_nonneg_left cost (by positivity)
       _=(4*m/a)*(n:ℝ)⁻¹:=by rw [mul_inv_rev,div_eq_mul_inv];ring
       _≤C*(sqrt (n:ℝ))⁻¹:=mul_le_mul (by dsimp only [C];linarith) ((inv_le_inv₀ np ns).2 sf) (inv_nonneg.mpr np.le) cp.le

/-- True fixed cutoff and n^{-1/2} exceptional-set cost hold before any
fitted or raw thresholds and for every population in the class. -/
theorem sample_covariance_core (p:ℕ)[NeZero p]{κ Λ M:ℝ}(kp:0<κ)(mp:0≤M):
    ∃K V:ℝ,1≤K ∧ 0<V ∧ ∀(n:ℕ)[NeZero n](P:RowLaw p),standardRows P→momentBound P 3 M→spectralBounds P κ Λ→
      ∃S:Set (Rows n p),(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real S≤V*(sqrt (n:ℝ))⁻¹ ∧
      ∀x∉S,covarianceCore K κ x:=by
  obtain ⟨K,δ,k1,dp,comp⟩:=third_moment_two_parent_covariance p (Λ:=Λ) kp mp
  obtain ⟨V,vp,root⟩:=means_root_cost (Fintype.card (Term p)) (sq_pos_of_pos (show 0<K by linarith only [k1])) dp
  refine ⟨K,V,k1,vp,?_⟩
  intro n _ P std mom sp;obtain ⟨S,size,good⟩:=comp n P std mom sp
  exact ⟨S,size.trans (root _ NeZero.one_le),fun x hx=>(good x hx).1⟩
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.sample_covariance_core
