import Envelope
import PatternBridge
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments GrowingGaussian CutProjection Real Filter MeasureTheory
open scoped Topology BigOperators

private theorem gaussianOrderOne (κ:ℝ):1≤gaussianOrderConstant κ:=by
  unfold gaussianOrderConstant
  simpa only [one_mul] using mul_le_mul (one_le_exp (by norm_num : (0:ℝ)≤4)) (le_max_left (1:ℝ) (262144/√κ)) zero_le_one (exp_pos _).le

/-- Population rectangle comparison for the actual iid Gaussian-removed
Taylor operator. All the Gaussian derivative and cutoff estimates have
already been discharged in the model parameters. -/
theorem populationPolynomialApproximation (s:ℕ) (ss:2≤s) {q M κ K B₁:ℝ} (lo:(s+1:ℕ)≤q) (hi:q≤(s+2:ℕ))
    (hM:0≤M) (hb:0<B₁) (hk:0<κ) (hK:0<K):
    ∃ C:ℝ,0<C ∧ ∀ᶠ D:ℝ in atTop,∀{n p:ℕ},0<n→0<p→
    tailScale n p q≤exp (1-D)→(wScale n p)^s≤exp (1-D)→
    ∀(P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ) (B:Set (Vec p)),standardRows P→momentBound P q M→
    spectralBounds P κ K→(∀i j,(∑z,A i z*A j z)=correl P i j)→isRectangle B→
    |testedQm P (D*paperX n p)⁻¹ n (physicalCap B₁ D) A B-expansion P A B s n|≤
      C*√(gaussianBoundary A B 0)*(tailScale n p q*D^q+(wScale n p)^s):=by
  obtain ⟨C,cp,h⟩:=paperPolynomialComparison s ss lo hi hM hb (gaussianOrderOne κ)
  refine ⟨C,cp,?_⟩
  filter_upwards [h] with D hh
  intro n p hn hp t w P A B std mom sp fac rect
  exact hh hn hp t w P A B _ (sqrt_nonneg _) std mom (population_mixedGaussianBound hp P A hk hK std sp fac rect _)

/-- Same unrestricted zero-third-moment comparison with no cubic scale
among either hypotheses or conclusions. -/
theorem populationZeroPolynomialApproximation {q M κ K B₁:ℝ} (lo:3≤q) (hi:q≤4)
    (hM:0≤M) (hb:0<B₁) (hk:0<κ) (hK:0<K):
    ∀ᶠ D:ℝ in atTop,∀{n p:ℕ},0<n→0<p→tailScale n p q≤exp (1-D)→
    ∀(P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ) (B:Set (Vec p)),standardRows P→momentBound P q M→
    spectralBounds P κ K→(∀i j,(∑z,A i z*A j z)=correl P i j)→isRectangle B→
    (∀i j k,(∫z:Vec p,z i*z j*z k ∂(P:MeasureTheory.Measure _))=0)→
    |testedQm P (D*paperX n p)⁻¹ n (physicalCap B₁ D) A B-expansion P A B 2 n|≤
      2*√(gaussianBoundary A B 0)*(tailScale n p q*D^q):=by
  filter_upwards [paperZeroPolynomialComparison lo hi hM hb (gaussianOrderOne κ)] with D hh
  intro n p hn hp t P A B std mom sp fac rect third
  exact hh hn hp t P A B _ (sqrt_nonneg _) std mom third (population_mixedGaussianBound hp P A hk hK std sp fac rect _)

def uniformOrderConstant (s:ℕ) (H M:ℝ):ℝ:=
  ∑j∈Finset.range s,∑d∈Finset.range (3*j+1),((d+1:ℕ):ℝ)*2^d*((H*d)^d*((j+1:ℕ):ℝ)*2^d*(32*(1+M))^d)

theorem retainedPopulationCoefficients {p s n:ℕ} (hn:0<n) (hp:0<p) (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ)
    (B:Set (Vec p)) {q M κ K:ℝ} (lo:(s+1:ℕ)≤q) (hM:0≤M) (hk:0<κ) (hK:0<K)
    (std:standardRows P) (mom:momentBound P q M) (sp:spectralBounds P κ K)
    (fac:∀i j,(∑z,A i z*A j z)=correl P i j) (rect:isRectangle B) {j:ℕ} (js:j<s):
    |((√n)⁻¹)^j*signedCoefficient P A B s j|≤
      uniformOrderConstant s (gaussianOrderConstant κ) M*√(gaussianBoundary A B 0)*(wScale n p)^j:=by
  let H:=gaussianOrderConstant κ
  let C:=32*(1+M)
  let E:=fun j:ℕ=>∑d∈Finset.range (3*j+1),((d+1:ℕ):ℝ)*2^d*((H*d)^d*((j+1:ℕ):ℝ)*2^d*C^d)
  have h0:0≤H:=(show (0:ℝ)≤1 by norm_num).trans (gaussianOrderOne κ)
  have c0:0≤C:=by dsimp [C];positivity
  have q0:0≤q:=(Nat.cast_nonneg _).trans lo
  have el:1≤ell p:=by dsimp [ell];linarith [log_nonneg (by exact_mod_cast hp : (1:ℝ)≤p)]
  have x1:1≤√(ell p):=by rw [←sqrt_one];exact sqrt_le_sqrt el
  have b:=actualCoefficientEnvelope P A B s j n q0 lo hM x1 h0 (sqrt_nonneg _) hn mom (population_mixedGaussianBound hp P A hk hK std sp fac rect _)
  have w:=(exactScales n p hn hp (q:=q) (D:=1) (by norm_num)).2.2
  rw [w] at b
  have e0 (k:ℕ):0≤E k:=by dsimp [E];apply Finset.sum_nonneg;intro d _;positivity
  have e:E j≤uniformOrderConstant s H M:=Finset.single_le_sum (fun k _=>e0 k) (Finset.mem_range.mpr js)
  have wp:0≤wScale n p:=by rw [←w];positivity
  exact b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (sqrt_nonneg _)) (pow_nonneg wp _))

/-- The coarse-input envelope in PopulationAssembly is unconditional in
dimension and requires no Cramér condition. -/
theorem coarsePopulationCoef {p s n:ℕ} (hn:0<n) (hp:0<p) (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ)
    (B:Set (Vec p)) {q M κ K:ℝ} (lo:(s+1:ℕ)≤q) (hM:0≤M) (hk:0<κ) (hK:0<K)
    (std:standardRows P) (mom:momentBound P q M) (sp:spectralBounds P κ K)
    (fac:∀i j,(∑z,A i z*A j z)=correl P i j) (rect:isRectangle B) {j:ℕ} (js:j<s):
    |((√n)⁻¹)^j*signedCoefficient P A B s j|≤
      uniformOrderConstant s (gaussianOrderConstant κ) M*(1+(wScale n p)^s):=by
  let E:=uniformOrderConstant s (gaussianOrderConstant κ) M
  have h0:0≤gaussianOrderConstant κ:=(by norm_num : (0:ℝ)≤1).trans (gaussianOrderOne κ)
  have e0:0≤E:=by dsimp [E,uniformOrderConstant];apply Finset.sum_nonneg;intro k _;apply Finset.sum_nonneg;intro d _;positivity
  have b:=retainedPopulationCoefficients hn hp P A B lo hM hk hK std mom sp fac rect js
  have pr:gaussianBoundary A B 0≤1:=measureReal_le_one
  have sq1:√(gaussianBoundary A B 0)≤1:=by simpa using sqrt_le_sqrt pr
  have w0:0≤wScale n p:=by rw [←population_cubic_identity hn hp];dsimp [paperX];positivity
  have wj:(wScale n p)^j≤1+(wScale n p)^s:=by
    by_cases c:wScale n p≤1
    · exact (pow_le_one₀ w0 c).trans (by linarith [pow_nonneg w0 s])
    · exact (pow_le_pow_right₀ (le_of_not_ge c) js.le).trans (by linarith)
  change |_ * _|≤E*_
  apply b.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left sq1 e0) wj (pow_nonneg w0 _) (mul_nonneg e0 zero_le_one)).trans_eq
  rw [mul_one]
end SelfNormalized.RowCoefficient
