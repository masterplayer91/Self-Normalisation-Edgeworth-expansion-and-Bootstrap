import FixedNoiseRates
import FixedTangentMeasure
import FixedActualFourier
import FixedFrozenEnergy
import TiltIntegrable

noncomputable section
namespace SelfNormalized.FixedDimension
open MeasureTheory ProbabilityTheory Real Filter Finset
open Specification Experiments CutProjection ProjectionDisk ShiftedInversion
open ProjectedSandwich (event factorLaw factorLaw_marginal)
open scoped BigOperators Topology

/-- The genuine, unsmoothed affine tangent sample on a positive orthant has
exactly the population two-term Edgeworth expansion of the self-normalized
statistic. The bound is uniform in all positive, strict or closed thresholds in
the indicated window. The sample cutoff may depend on the largest face. -/
theorem tangent_orthant {p:ℕ} (pp:0<p) {M κ K b ρ:ℝ} (m0:0≤M)(kp:0<κ)(Kp:0<K)
    (bc:0<b)(ρ0:0≤ρ)(ρ1:ρ<1):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)(t:Vec p)(s:Fin p→Bool)(q H:ℝ),
    3≤q→q≤4→momentBound P q M→standardRows P→spectralBounds P κ K→projectedGap P p b ρ→
    (∀i j,(∑k,A i k*A j k)=correl P i j)→(∀i,0≤t i ∧ t i≤H)→1≤H→H≤1+∑j,t j→H≤(n:ℝ)^(1/64:ℝ)→
    let r:=(sqrt n)⁻¹;let τ:=(r*H)⁻¹
    |(Measure.pi fun _:Fin n=>(P:Measure (Vec p))).real {x | tangentSample τ r t x ∈ event s t}-
        expansion P A (event s t) 2 n| ≤ C*(n:ℝ)^(1-q/2):=by
  obtain ⟨U,up,band⟩:=actual_fourier pp m0 kp Kp bc ρ0 ρ1
  obtain ⟨D,dp,noise⟩:=fixed_noise_rates p 16
  let W:=sqrt (frozenEnergyBudget p M κ)
  have wp:0≤W:=sqrt_nonneg _
  refine ⟨D*(1+U+W),by positivity,?_⟩
  filter_upwards [band,noise,eventually_ge_atTop 1] with n all remove n1
  intro P A t str q H q3 q4 mom std sp gap fac ht h1 charge hmax r τ
  have nn:1≤(n:ℝ):=by exact_mod_cast n1
  have hn:0<n:=by omega
  have rp:0<r:=by dsimp [r];positivity
  have τp:0<τ:=by dsimp [τ];positivity
  have bl:(n:ℝ)⁻¹≤(n:ℝ)^(1-q/2):=by rw [←rpow_neg_one];exact rpow_le_rpow_of_exponent_le nn (by linarith)
  have fh:=all P A t q H q3 q4 mom std sp gap fac ht h1 hmax
  let g:=frozenReference P A n t
  obtain ⟨gm,gl,gf,ge⟩:=frozen_reference_facts P A n t q3 kp Kp mom std sp fac
  have energy:=sqrt_le_sqrt (frozen_reference_energy pp hn P A t q3 m0 kp Kp mom std sp fac h1 hmax (fun i=>by rw [abs_of_nonneg (ht i).1];exact (ht i).2))
  have l2: sqrt (∫x,(g x)^2 ∂factorLaw A)≤W*n:=energy.trans (le_mul_of_one_le_right wp nn)
  have diag(i:Fin p):(A*A.transpose) i i=1:=(fac i i).trans (std i).2
  have raw:=remove (tangentLaw n P τ r t) (factorLaw A) g t str bl (by linarith) up.le wp charge (sum_nonneg fun i _=>(ht i).1)
    (factorLaw_marginal A diag) gm gl l2 (tangent_exponential n P τ r τp.le t)
    (gaussian_signed_tilt_integrable A 1 g gl)
  have fy(ξ:Vec p):transform (factorLaw A) g id 1 ξ=frozenTransform P r t ξ:=gf 1 ξ
  apply le_trans _ (raw (by simp_rw [tangent_transform,fy];exact fh))
  have e:=map_measureReal_apply (μ:=Measure.pi fun _:Fin n=>(P:Measure (Vec p))) (tangentSample_meas τ r t) (eventMeas str t)
  change (tangentLaw n P τ r t).real (event str t)=_ at e
  rw [e,ge];rfl
end SelfNormalized.FixedDimension
