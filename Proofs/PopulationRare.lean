import AllLevelEnvelope
import Scales

noncomputable section
namespace SelfNormalized.RareGaussian
open MeasureTheory Set Real Filter Matrix
open scoped BigOperators Topology
open SelfNormalized.Specification SelfNormalized.Occupancy SelfNormalized.Experiments SelfNormalized.RowCoefficient SelfNormalized.CutProjection

/-- A single class-wide large-intersection constant, with the cutoff determined by the ambient
dimension p, for every marginal law at any face dimension k. Applies unchanged in the long
zero-third-moment range where no condition on the cubic scale is available. -/
theorem population_rare_envelope (s:ℕ) (ss:2≤s) {q M κ K B:ℝ}
    (lo:(s+1:ℕ)≤q) (hi:q≤(s+2:ℕ)) (hM:0≤M) (hk:0<κ) (hK:0<K) (hB:1≤B) :
    ∃ C:ℝ,0<C ∧ ∀ᶠ D:ℝ in atTop, ∀{n p k m:ℕ} (P:RowLaw k) (A R:Mat k) (u:Fin k→Bool)
      (t:Fin k→ℝ) {H:ℝ},0<n → 0<p → 1≤m → standardRows P → momentBound P q M →
      tailScale n p q ≤exp (1-D) →
      ((wScale n p)^s ≤ exp (1-D) ∨ (s=2 ∧ ∀i j l, (∫v:Vec k, v i*v j*v l ∂(P:Measure _))=0)) →
      0≤H → (∀i,|t i|≤H) → 1+H≤B*D*sqrt (ell p) →
      A*A.transpose=R → (∀i j,R i j=R j i) →
      (∀z,κ*var z≤GaussianOrthant.bil R z z) → (∀z, GaussianOrthant.bil R z z≤K*var z) →
      |testedQm P (D*paperX n p)⁻¹ n m A (ProjectedSandwich.event u t)|≤
        exp (C*m*log (exp 1*m*D)+C*m*log (1+(k:ℝ)))*gaussianBoundary A (ProjectedSandwich.event u t) 0 := by
  obtain ⟨C,cp,h⟩:=all_levels_exponential hk hK hB
  refine ⟨C,cp,?_⟩
  have q0:0<q := lt_of_lt_of_le (by positivity) lo
  have ss1:1≤s:=by omega
  filter_upwards [tailCutEventually q0,cubicCutEventually ss1 (show (1:ℝ)≤1 by norm_num),
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (32*(1+M))] with D hb hc hD hX
  intro n p k m P A R u t H hn hp hm std mom tail regime hH ht face fac rs e₁ e₂
  have dp:0<D:=by linarith
  let x:=sqrt (ell p)
  let τ:=(D*paperX n p)⁻¹
  have x1:1≤x := by
    have el:1≤ell p := by dsimp [ell];linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp)]
    simpa only [sqrt_one] using sqrt_le_sqrt el
  have tb:=hb n p hn hp tail
  have cap : 32*(1+M)*(τ*((sqrt n)⁻¹*x))≤1:=by
    rw [(exactScales n p hn hp dp (q:=q)).1,←div_eq_mul_inv]
    exact (div_le_one dp).mpr hX
  have reg:(n:ℝ)≤τ^3 ∨ (s=2 ∧ ∀i j l, (∫v:Vec k, v i*v j*v l ∂(P:Measure _))=0) := by
    rcases regime with small|sym
    · exact Or.inl (hc n p 0 hn hp (by simpa using dp.le) small).1
    · exact Or.inr sym
  have lb:=log_budget_model P std s n lo hi tb.1 hM (show 0≤x by linarith) mom ss1 tb.2 cap reg
  exact h P τ x n m A R u t hm hD x1 hH ht face lb fac rs e₁ e₂

end SelfNormalized.RareGaussian
