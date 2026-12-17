import IndependentCoarse
import IndependentRate
import IndependentMarginalTails
noncomputable section
namespace SelfNormalized.IndependentExpansion
open Specification Experiments RowCoefficient GrowingGaussian ScalarEdgeworth
open MeasureTheory ProbabilityTheory Real TwoTermProducts Set Filter
open scoped BigOperators

theorem budgetMono {q u v w H x:ℝ}(hq:0≤q)(hu:0≤u)(hv:0≤v)(hw:0≤w)(hx:|x|≤H)(hH:0≤H):
    rowBudget q u v w x≤rowBudget q u v w H:=by
  unfold rowBudget;rw [abs_of_nonneg hH]
  gcongr <;> positivity

set_option maxHeartbeats 1000000 in
/-- Uniform in n, p, all rectangles, and all heterogeneous coordinate laws.
The only distributional error premise is the scalar moderate-range Edgeworth
estimate, with the correct skew polynomial and level-dependent Gaussian weight.
Take z=1 generally and z=0 when all marginal third moments vanish. -/
theorem lawOfScalarRelative {q M κ K D c:ℝ}(q3:3<q)(q4:q≤4)(M0:0≤M)(kp:0<κ)(Kp:0<K)
    (D0:0≤D)(c0:0<c):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ),0<n→0<p→∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)
    (μ:Fin p→Measure ℝ)[∀j,IsProbabilityMeasure (μ j)],
    (P:Measure (Vec p))=Measure.pi μ→standardRows P→momentBound P q M→spectralBounds P κ K→
    (∀i j,(∑l,A i l*A j l)=correl P i j)→∀ z:ℝ,z=0∨z=1→
    (∀j,exp 2*|∫t:ℝ,t^3 ∂μ j|≤D*z)→
    (∀(i:Fin p)(x:ℝ),rowBudget q (D*rowU q n) (D*rowV z n) (D*rowW z n) x≤c→
      |Fcdf n (μ i) x-gaussianCdf x-(√(n:ℝ))⁻¹*skewFace (∫t:ℝ,t^3 ∂μ i) x|≤
        rowBudget q (D*rowU q n) (D*rowV z n) 0 x*Gtail x)→
    ∀B:Set (Vec p),isRectangle B→|rectangleMass P n B-expansion P A B 2 n|≤C*errorScale q z n p:=by
  obtain ⟨C,d,Cp,dp,h⟩:=uniformSmallBudget (q:=q) (K:=D) (c:=c) (by linarith) q4 D0 c0
  obtain ⟨N,hN⟩:=eventually_atTop.1 h
  let N':ℕ:=max N 1
  have Np:0<(N':ℝ):=by exact_mod_cast (show 0<N' from Nat.succ_le_iff.mp (le_max_right _ _))
  let d':=min d ((N':ℝ)^((q-2)/2))⁻¹
  have dp':0<d':=lt_min dp (inv_pos.mpr (rpow_pos_of_pos Np _))
  let E:=1+uniformOrderConstant 2 (gaussianOrderConstant κ) M
  have g0:0≤gaussianOrderConstant κ:=by unfold gaussianOrderConstant;positivity
  have E0:0≤E:=by
    apply add_nonneg (by norm_num);unfold uniformOrderConstant
    apply Finset.sum_nonneg;intro _ _;apply Finset.sum_nonneg;intro _ _;positivity
  refine ⟨max C (E*(1+d'⁻¹)),lt_of_lt_of_le Cp (le_max_left ..),?_⟩
  intro n p hn hp P A μ ip pop std mom sp fac z zz sk scalar B rb
  have el:1≤ell p:=by dsimp [ell];linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp)]
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have tu:0≤tailScale n p q:=div_nonneg (rpow_nonneg (by linarith) _) (rpow_nonneg np.le _)
  let R:=errorScale q z n p
  have uR:tailScale n p q≤R:=le_add_of_nonneg_right (sq_nonneg _)
  have R0:0≤R:=tu.trans uR
  have z0:0≤z:=by rcases zz with rfl|rfl <;> norm_num
  have z1:z≤1:=by rcases zz with rfl|rfl <;> norm_num
  have zero (e:z=0)(i): (∫t:ℝ,t^3 ∂μ i)=0:=by
    have h:=sk i;rw [e,mul_zero] at h
    exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right h (exp_pos _))
  by_cases big:d'≤R
  · apply (coarseIndependent hn hp P A μ pop std kp Kp M0 q3.le mom sp fac zz zero B rb).trans
    have h1:1≤d'⁻¹*R:=by simpa [inv_mul_cancel₀ dp'.ne'] using (mul_le_mul_of_nonneg_left big (inv_nonneg.mpr dp'.le))
    calc E*(1+R)≤E*((1+d'⁻¹)*R):=mul_le_mul_of_nonneg_left (by linarith) E0
         _≤_:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_right ..) R0
  have nN:N≤n:=by
    by_contra bad
    have nn:n≤N':=(Nat.le_of_lt (lt_of_not_ge bad)).trans (le_max_left ..)
    have dom:((N':ℝ)^((q-2)/2))⁻¹≤((n:ℝ)^((q-2)/2))⁻¹:=
      inv_anti₀ (rpow_pos_of_pos np _) (rpow_le_rpow np.le (by exact_mod_cast nn) (by linarith))
    have nR:((n:ℝ)^((q-2)/2))⁻¹≤tailScale n p q:=by
      unfold tailScale;rw [div_eq_mul_inv];simpa using mul_le_mul_of_nonneg_right (one_le_rpow el (by linarith : 0≤q/2)) (inv_nonneg.mpr (rpow_nonneg np.le _))
    exact big ((min_le_right ..).trans (dom.trans (nR.trans uR)))
  obtain ⟨hH,ha,he⟩:=hN n nN p z hp z0 z1 ((le_of_lt (lt_of_not_ge big)).trans (min_le_left ..))
  have u0:0≤D*rowU q n:=by unfold rowU;positivity
  have v0:0≤D*rowV z n:=by unfold rowV;positivity
  have w0:0≤D*rowW z n:=by unfold rowW;positivity
  have H0:0≤height n p:=sqrt_nonneg _
  apply (independentFromLocalScalar hp P A μ pop std kp Kp q3.le (by linarith) mom sp fac u0 v0 w0 H0
    (hH.trans (min_le_right ..)) _ ha _ B rb).trans (he.trans (mul_le_mul_of_nonneg_right (le_max_left ..) R0))
  · intro j
    have h:=mul_le_mul_of_nonneg_right (sk j) (inv_nonneg.mpr (sqrt_nonneg (n:ℝ)))
    unfold rowW;convert h using 1 <;> ring
  · intro i x hx
    exact scalar i x ((budgetMono (by linarith) u0 v0 w0 hx H0).trans (hH.trans (min_le_left ..)))

end SelfNormalized.IndependentExpansion
