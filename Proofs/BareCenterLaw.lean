import CalibratedBiasCenter
import RawFrozenRate
open MeasureTheory Real Set Filter Finset Function Matrix ProbabilityTheory Metric
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification CubeTensorMoments CubeDensityChart EmpiricalGaussian EmpiricalCube EmpiricalPrice
set_option maxHeartbeats 600000

/-- Two retained orders of the uncalibrated moving-scatter Gaussian center,
for the numerical covariance factor actually selected by the bootstrap. -/
theorem bare_center_law {p}[NeZero p](C:ℝ)(q:FisherState p→ℝ){κ Λ η:ℝ}
    (kp:0<κ)(lp:0<Λ)(ep:0<η)(qr:ContDiff ℝ 7 q)(qpos:∀s,0<q s)(cc:∀s,q s<C)
    (ge:∀s∈spectralClass p κ Λ η 1,q=ᶠ[𝓝 s]scatterRadius p):
    ∃B:ℝ,0<B ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw p){M:ℝ},0≤M→standardRows P→
      momentBound P 6 M→spectralBounds P κ Λ→∀a∈Icc η (1-η),
      let s:FisherState p:=(correl P,a);let e:=bareNuisance s;let A:=canonicalFactor P
      let D:=fun j:ℕ=>plainReference j C q e;let μ:=rankCoupling P
      let X:=fun x:RankDraw p=>x.1;let Y:=fun x:RankDraw p=>A.mulVec x.2
      let h:=(sqrt (n:ℝ))⁻¹;let z:=h^2;let t:ℝ:=(n.choose 2:ℝ)*h^6
      |finiteRankCenter D μ X Y s.1 z t-(a+(sectionTwoSymbol P a+canonicalBias p P a)/(n:ℝ))|≤B*ratePrice n M:=by
  cases p with
  | zero=>exact False.elim (NeZero.ne (0:ℕ) rfl)
  | succ p=>
    obtain ⟨H,hp,hd⟩:=canonical_center_difference (p:=p) C q kp lp ep qr qpos cc ge
    obtain ⟨J,jp,frozen⟩:=uniform_frozen_center (p:=p+1) kp lp ep
    refine ⟨H+J,by positivity,?_⟩
    filter_upwards [hd,eventually_ge_atTop (4:ℕ)] with n hn n4
    intro _ P M mp std mom sp a ac s e A D μ X Y h z t
    have data:=canonical_nuisance P kp lp ep ac std sp
    let r:=factorRadius A a
    have rad:q s=r:=(ge s data.1).eq_of_nhds.trans data.2.2.2.2.2.2
    have cp:r<C:=rad ▸ cc s
    have fr:=frozen P mp std sp mom a ac C n n4 cp
    have un:=hn P mp std mom sp a ac A data.2.2.1
    have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos n)
    have h2:h^2=(n:ℝ)⁻¹:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le]
    have tval:t=(n.choose 2:ℝ)/(n:ℝ)^3:=by dsimp only [t];rw [show h^6=(h^2)^3 by ring,h2,inv_pow,div_eq_mul_inv]
    let c:=frozenCenter P A (Matrix.of (correl P))⁻¹ r C z t
    let v:=finiteRankCenter D μ X Y s.1 z t
    let raw:=sectionTwoSymbol P a/(n:ℝ);let bias:=canonicalBias (p+1) P a/(n:ℝ)
    have f:|c-(a+raw)|≤J*ratePrice n M:=by dsimp only [c,z];rw [h2,tval];exact fr
    have u:|v-c-bias|≤H*ratePrice n M:=by
      have eq:finiteRankCenter (fun j:ℕ=>plainReference j C Prod.snd (frozenNuisance q e)) μ X Y s.1 z t=c:=by
        change finiteRankCenter (fun j:ℕ=>referenceOrdinate j (correl P) (invEntries (correl P)) Prod.snd (q s) C 0 0 0)
          μ X Y s.1 z t=_
        rw [rad];rfl
      change |v-finiteRankCenter (fun j:ℕ=>plainReference j C Prod.snd (frozenNuisance q e)) μ X Y s.1 z t-bias|≤_ at un
      rw [eq] at un
      simpa only [ratePrice,mul_div_assoc] using un
    change |v-(a+(sectionTwoSymbol P a+canonicalBias (p+1) P a)/(n:ℝ))|≤_
    rw [add_div,show v-(a+(sectionTwoSymbol P a/(n:ℝ)+canonicalBias (p+1) P a/(n:ℝ)))=(v-c-bias)+(c-(a+raw)) by dsimp only [raw,bias];ring]
    exact (abs_add_le ..).trans ((add_le_add u f).trans_eq (by ring))
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.bare_center_law
