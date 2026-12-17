import SelfNormalized.Section819FixedEnvelope
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

/-- An unprojected, deterministic-coefficient expansion simultaneous on the
central interval. Only the envelope depends on the sample besides the
explicit average of centered row scores. -/
theorem uniform_fixed_CDF (h:Parameters ν B η β M κ U u γ):
    ∃K:ℝ,0<K ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∃W:Rows n p→ℝ,Charge (sample P n) W (K*(logSize n p^3/n)) ∧
    ∀x:Rows n p, ∀t:ℝ,curve A t∈Icc η (1-η) →
      |wildCDF ν t x-fixedRank P A x t|≤W x:=by
  obtain ⟨K,d,kp,dp,main⟩:=fixed_envelope h
  obtain ⟨S,covers⟩:=finite_levels (η:=η) dp
  refine ⟨1+S.card*K,by positivity,?_⟩
  intro n p _ _ P A data fac
  let r:=logSize n p^3/n
  have rn:0≤r:=by unfold r;rw [←rate_squared];positivity
  let μ:=sample P n
  have local_bound(b:Icc η (1-η)):
      ∃W:Rows n p→ℝ,Charge μ W (K*r) ∧
        ∀x t, |curve A t-b|≤d → |wildCDF ν t x-fixedRank P A x t|≤W x:=by
    let s:=factorRadius A b
    have fh:curve A s=b:=reference_level P A data.std fac h.eta_pos b.2
    obtain ⟨W,cost,out⟩:=main n p P A data fac s (by rw [fh];exact b.2)
    rw [fh] at out
    exact ⟨W,cost,out⟩
  choose W cost bound using local_bound
  have u:=charge_finset W S cost
  refine ⟨_,⟨u.meas,u.nn,u.int,u.est.trans ?_⟩,?_⟩
  · change (S.card:ℝ)*(K*r)≤(1+S.card*K)*r
    linarith only [rn]
  · intro x t ct
    obtain ⟨b,hb,hit⟩:=covers (curve A t) ct
    exact (bound b x t hit).trans (single_le_sum (f:=fun i=>W i x) (fun i _=>(cost i).nn x) hb)

/-- The signed error at a deterministic point can now be averaged, without
an exceptional set or any projection of the affine approximation. -/
theorem averaged_CDF (h:Parameters ν B η β M κ U u γ):
    ∃K:ℝ,0<K ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    |(∫x:Rows n p,wildCDF ν s x ∂sample P n)-curve A s| ≤ K*(logSize n p^3/n):=by
  obtain ⟨K,kp,m⟩:=uniform_fixed_CDF h
  refine ⟨K,kp,?_⟩
  intro n p _ _ P A data fac s cent
  obtain ⟨W,cw,out⟩:=m n p P A data fac
  obtain ⟨fi,fe⟩:=fixed_centered (n:=n) (Move.design data) A s
  have ci:Integrable (fun x:Rows n p=>wildCDF ν s x) (sample P n):=by
    refine (integrable_const (1:ℝ)).mono' (SelfNormalized.WildCube.wildCDF_measurable ν s).aestronglyMeasurable ?_
    filter_upwards with x
    have e:=SelfNormalized.WildCube.wildCDF_mem ν s x
    rw [Real.norm_eq_abs,abs_of_nonneg e.1]
    exact e.2
  rw [←fe,←integral_sub ci fi]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono (ci.sub fi).abs cw.int (fun x=>out x s cent)).trans cw.est)

end OrdinaryWildThreeHalves.EvenFit
