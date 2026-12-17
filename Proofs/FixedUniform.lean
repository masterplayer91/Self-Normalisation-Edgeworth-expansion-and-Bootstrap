import FixedAssembly
noncomputable section
namespace SelfNormalized.FixedRectangle
open MeasureTheory Specification Experiments RowCoefficient Finset Real PopulationAssembly CoarseSample GrowingGaussian Filter
open scoped BigOperators Matrix Topology

private theorem elementary_bound {p n} (P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)
    {q M κ K:ℝ}(hn:0<n)(hp:0<p)(q3:3≤q)(m0:0≤M)(kp:0<κ)(Kp:0<K)
    (std:standardRows P)(mom:momentBound P q M)(sp:spectralBounds P κ K)
    (fac:∀i j,(∑l,A i l*A j l)=correl P i j)(S:Set (Vec p))(rs:isRectangle S):
    |rectangleMass P n S-expansion P A S 2 n|≤
      2+|uniformOrderConstant 2 (gaussianOrderConstant κ) M| *(ell p)^(3/2:ℝ):=by
  let E:=uniformOrderConstant 2 (gaussianOrderConstant κ) M
  have corr:=retainedPopulationCoefficients (s:=2) (j:=1) hn hp P A S (by simpa using q3) m0 kp Kp std mom sp fac rs (by decide)
  simp only [pow_one] at corr
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  letI:IsProbabilityMeasure (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))):=Measure.pi.instIsProbabilityMeasure _
  have a:rectangleMass P n S≤1:=measureReal_le_one
  have g:gaussianBoundary A S 0≤1:=measureReal_le_one
  have g0:0≤gaussianBoundary A S 0:=ENNReal.toReal_nonneg
  have sg:√(gaussianBoundary A S 0)≤1:=by simpa using sqrt_le_sqrt g
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  have l0:0≤ell p:=by dsimp [ell];linarith [log_nonneg (by exact_mod_cast hp:1≤(p:ℝ))]
  have v:wScale n p≤(ell p)^(3/2:ℝ):=div_le_self (by positivity) (by simpa using sqrt_le_sqrt n1)
  have vv:0≤wScale n p:=by dsimp [wScale];positivity
  have ec:E*√(gaussianBoundary A S 0)≤|E|:=
    (mul_le_mul_of_nonneg_right (le_abs_self E) (sqrt_nonneg _)).trans (mul_le_of_le_one_right (abs_nonneg _) sg)
  have cr:=corr.trans (mul_le_mul ec v vv (abs_nonneg E))
  have a0:0≤rectangleMass P n S:=ENNReal.toReal_nonneg
  rw [expansion_two_terms]
  have d:|rectangleMass P n S-gaussianBoundary A S 0|≤2:=by
    apply (abs_sub ..).trans;rw [abs_of_nonneg a0,abs_of_nonneg g0];linarith
  rw [sub_add_eq_sub_sub]
  exact (abs_sub ..).trans (add_le_add d cr)

/-- The log-free fixed-p conclusion follows from the retained orthant estimate
at the same moment order. Early sample sizes and the original O(log n) projection
rank are handled uniformly in the row law. -/
theorem fixed_of_central (p:ℕ)(hp:0<p) {q M κ K b ρ rank:ℝ} (hq:3≤q)(q4:q≤4)(M0:0≤M)(kp:0<κ)(Kp:0<K)(rp:0<rank)
    (central:∀k,0<k→k≤p→Central k q M κ K b ρ):
    ∃C:ℝ,0<C ∧ ∀n:ℕ,0<n→∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ),
      standardRows P→momentBound P q M→spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→
      projectedGap P ⌈rank*(1+log n)⌉₊ b ρ→∀S,isRectangle S→
      |rectangleMass P n S-expansion P A S 2 n|≤C/(n:ℝ)^((q-2)/2):=by
  obtain ⟨C,c0,evt⟩:=central_to_all p hq q4 M0 kp Kp central
  have ranks:∀ᶠ n:ℕ in atTop,(p:ℝ)≤rank*(1+log (n:ℝ)):=by
    have ev:∀ᶠ n:ℕ in atTop,(p:ℝ)/rank≤log (n:ℝ):=(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    filter_upwards [ev] with n le
    have ok:=(div_le_iff₀ rp).mp le;linarith
  obtain ⟨N,ok⟩:=eventually_atTop.1 (evt.and ranks)
  let H:=2+|uniformOrderConstant 2 (gaussianOrderConstant κ) M| *(ell p)^(3/2:ℝ)
  have l0:0≤ell p:=by unfold ell;linarith [log_nonneg (by exact_mod_cast hp:1≤(p:ℝ))]
  have hp0:0≤H:=by dsimp [H];positivity
  refine ⟨1+C+H*(N+1),by positivity,?_⟩
  intro n hn P A std mom spec fac gap S rs
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  have den:0<(n:ℝ)^((q-2)/2):=rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  by_cases hN:N≤n
  · obtain ⟨estimate,rankok⟩:=ok n hN
    have hr:p≤⌈rank*(1+log (n:ℝ))⌉₊:=by exact_mod_cast rankok.trans (Nat.le_ceil _)
    exact (estimate P A std mom spec fac (fun J ne card=>gap J ne (card.trans hr)) S rs).trans
      (div_le_div_of_nonneg_right (by linarith only [mul_nonneg hp0 (show (0:ℝ)≤N+1 by positivity)]) den.le)
  · have k:(n:ℝ)≤N+1:=by exact_mod_cast (show n≤N+1 by omega)
    have nr:(n:ℝ)^((q-2)/2)≤n:=(rpow_le_rpow_of_exponent_le n1 (show (q-2)/2≤1 by linarith)).trans_eq (rpow_one _)
    apply (elementary_bound P A hn hp hq M0 kp Kp std mom spec fac S rs).trans
    apply (le_div_iff₀ den).mpr
    exact (mul_le_mul_of_nonneg_left (nr.trans k) hp0).trans (by linarith)
end SelfNormalized.FixedRectangle
