import CubeGaussianEndpointRate
import EmpiricalLiftProjection
import FixedFrozenReference
import WhiteTube
open MeasureTheory Real Set Matrix Finset
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Experiments Specification ShiftedInversion FixedDimension CutProjection GaussianSymbols

/-- Uniform inverse bound for any population Gaussian factor. -/
theorem inverse_bound {p:ℕ} (P:RowLaw p) (A B:Matrix (Fin p) (Fin p) ℝ)
    {κ K:ℝ} (kp:0<κ) (sp:spectralBounds P κ K)
    (fac:∀i j,(∑l,A i l*A j l)=correl P i j) (inv:B*A=1) :
    ∀x:Vec p, ‖x‖≤sqrt ((p:ℝ)/κ)*‖A*ᵥx‖:=by
  have gram:A*A.transpose=correl P:=by ext i j;exact fac i j
  have rows(i:Fin p): ∑l,(B i l)^2 ≤ 1/κ:=by
    have v : κ*(∑l,(B i l)^2)≤GaussianOrthant.bil (correl P) (B i) (B i):=by simpa [GaussianOrthant.bil,mul_assoc] using (sp (B i)).1
    rw [bil_white A (correl P) gram (B i)] at v
    have wi (j:Fin p):whiteReal A (B i) j = (1:Matrix (Fin p) (Fin p) ℝ) i j:=congrFun (congrFun inv i) j
    simp_rw [wi] at v
    simp [Matrix.one_apply] at v
    exact (le_div_iff₀ kp).mpr (by linarith only [v,mul_comm κ (∑l,(B i l)^2)])
  have op (y:Vec p): ‖B*ᵥy‖≤sqrt ((p:ℝ)/κ)*‖y‖:=by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr;intro i
    have cs:=Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) univ (B i) y
    have y0:0≤∑j,(y j)^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    have r:=mul_le_mul (rows i) (energy_upper y) y0 (by positivity : (0:ℝ)≤1/κ)
    have cost:((B*ᵥy) i)^2 ≤ ((p:ℝ)/κ)*‖y‖^2:= by exact cs.trans (r.trans_eq (by ring))
    simpa only [Real.norm_eq_abs,Real.sqrt_sq_eq_abs,Real.sqrt_mul (by positivity:(0:ℝ)≤(p:ℝ)/κ),Real.sqrt_sq (norm_nonneg y)] using sqrt_le_sqrt cost
  intro x
  simpa only [Matrix.mulVec_mulVec,inv,Matrix.one_mulVec] using op (A*ᵥx)

/-- Quantitative Section 3.3 for the fitted Gaussian reference term. The
lower quantile in rad is computed under the centered rank-one downdate on
the same Gaussian numerator. The Cramér condition is needed only for the
first conclusion, which concerns actual non-Gaussian rows at the fixed radius. -/
theorem theorem_3_3_reference (p:ℕ)[NeZero p] {η M κ K b ρ:ℝ}
    (ep:0<η) (mp:0≤M) (kp:0<κ) (Kp:0<K) (bp:0<b) (r0:0≤ρ) (r1:ρ<1) :
    ∃C:ℝ,0<C ∧ ∀(P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ),
    standardRows P → momentBound P 4 M → spectralBounds P κ K →
    (∀i j,(∑l,A i l*A j l)=correl P i j) → liftGap P 2 b ρ →
    ∀ (n:ℕ),0<n → ∀ (a:ℝ),0<a → a≤1-η →
    let h:=(sqrt (n:ℝ))⁻¹
    let U:=A.mulVec
    let rad:Vec p→ℝ:=fun z=>let d:=fun j=>h*U z j; factorRadius (fittedFactor A d ((frozenInverse A)*ᵥd)) a
    |rectangleMass P n (cube (factorRadius A a))-a|≤ C/n ∧
    |(freq p).real {z|∀j,|U z j|≤rad z}-a|≤ C/n:=by
  have pp:0<p:=Nat.pos_of_ne_zero (NeZero.ne p)
  obtain ⟨D,d0,data⟩:=raw_cube_gaussian p pp mp kp Kp bp r0 r1
  obtain ⟨E,e0,ref⟩:=fitted_gaussian_reference (p:=p) ep (sqrt_nonneg ((p:ℝ)/κ))
  refine ⟨D+E,add_pos_of_pos_of_nonneg d0 e0,?_⟩
  intro P A std mom sp fac gap n hn a ap ah h U rad
  have dn:0<(n:ℝ):=by exact_mod_cast hn
  have diag(j:Fin p):(A*A.transpose) j j=1:=(fac j j).trans (std j).2
  obtain ⟨iv,_,_,_,_⟩:=GrowingGaussian.population_precision P A kp Kp std sp fac
  obtain ⟨l,r⟩:=frozen_inverse A iv
  have eq:gaussianBoundary A (cube (factorRadius A a)) 0 = a:=by
    let t:=factorRadius A a
    obtain ⟨_,_,_,rank⟩:=gaussian_cube_level A diag ep ap ah
    have mb:MeasurableSet (cube (p:=p) t):=by
      change MeasurableSet {x:Vec p|∀j,|x j|≤t}
      simp only [Set.setOf_forall];exact MeasurableSet.iInter (fun j=>measurableSet_le (measurable_pi_apply j).abs measurable_const)
    rw [←ProjectedSandwich.factorLaw_boundary A _ mb,ProjectedSandwich.factorLaw,map_measureReal_apply (by unfold Matrix.mulVec dotProduct;fun_prop) mb]
    have same: A.mulVec ⁻¹' cube t = {z|‖A*ᵥz‖≤t}:=by ext z;exact (pi_norm_le_iff_of_nonempty (A*ᵥz)).symm
    rw [same];exact rank
  constructor
  · have g:=data n hn P A std mom sp fac (EmpiricalLiftProjection.projected_of_lift P (by decide:2≤2) gap p) (factorRadius A a)
    rw [eq] at g; exact g.trans (div_le_div_of_nonneg_right (by linarith) dn.le)
  · have g:=ref A (frozenInverse A) r (inverse_bound P A (frozenInverse A) kp sp fac l) diag h a ap ah
    have hsq:h^2=(n:ℝ)⁻¹:=by dsimp [h];rw [inv_pow,sq_sqrt dn.le]
    apply g.trans
    rw [hsq,←div_eq_mul_inv];exact div_le_div_of_nonneg_right (by linarith) dn.le

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.theorem_3_3_reference
