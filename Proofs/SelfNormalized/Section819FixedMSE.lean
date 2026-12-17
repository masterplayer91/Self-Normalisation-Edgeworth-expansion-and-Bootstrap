import SelfNormalized.Section819FixedSquare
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

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)

open Scatter

theorem square_local (h:Parameters ν B η β M κ U u γ):
    ∃K d:ℝ,0<K ∧ 0<d ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    ∃W:Rows n p→ℝ, Charge (sample P n) W (K*(logSize n p^3/n)) ∧
      ∀x,∀t:ℝ, |curve A t-curve A s|≤d → (wildCDF ν t x-curve A t)^2 ≤W x:=by
  have up:=h.lower.trans_le h.ordered
  have ep:=h.eta_pos
  obtain ⟨d,dp,_,loc⟩:=local_interval up ep h.eta_lt
  obtain ⟨K,δ,kp,δp,main⟩:=fixed_envelope h
  let z:=maskZ κ U
  let F:=maskFactor κ U (windowCap κ η)^2 * sumBudget U η z
  have fn:0≤F:=mul_nonneg (sq_nonneg _) (exp_nonneg _)
  obtain ⟨L,lp,cc⟩:=mean_all h (maskZ_nn κ U) 1
  refine ⟨2*K+F*L,min d δ,by positivity,lt_min dp δp,?_⟩
  intro n p _ _ P A data fac s cent
  have data':=Move.design data
  obtain ⟨W,w,out⟩:=main n p P A data fac s cent
  have a:=cc n p P A data fac s cent
  have u:=(w.mul (by norm_num : (0:ℝ)≤2)).add (a.mul fn)
  rw [rate_squared,←mul_assoc (2:ℝ),←mul_assoc F,←add_mul] at u
  refine ⟨_,u,?_⟩
  intro x t ht
  obtain ⟨ct,_,near⟩:=loc p P A data' fac s cent t (ht.trans (min_le_left ..))
  have b:=(window_bound (n:=n) data' fac h.lower ep h.eta_lt ct).2.1
  have m:=fixed_square data' h.lower up A fac x b near ep cent
  have v:=SelfNormalized.WildCube.wildCDF_mem ν t x
  have e:|wildCDF ν t x-curve A t|≤1:=abs_le.mpr
    ⟨by linarith [v.1,ct.2],by linarith [v.2,ct.1]⟩
  have j:=out x t (ht.trans (min_le_right ..))
  have q:=(le_abs_self ((wildCDF ν t x-curve A t)*(wildCDF ν t x-fixedRank P A x t))).trans
    ((abs_mul ..).le.trans (mul_le_mul e j (abs_nonneg _) zero_le_one))
  change _ ≤ 2*W x+F*allWidth n P A s z 1 x
  change _ ≤ F*allWidth n P A s z 1 x at m
  linarith only [q,m,sq_nonneg (wildCDF ν t x-fixedRank P A x t)]
theorem uniform_square_CDF (h:Parameters ν B η β M κ U u γ):
    ∃K:ℝ,0<K ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∃W:Rows n p→ℝ,Charge (sample P n) W (K*(logSize n p^3/n)) ∧
    ∀x:Rows n p, ∀t:ℝ,curve A t∈Icc η (1-η) →
      (wildCDF ν t x-curve A t)^2≤W x:=by
  obtain ⟨K,d,kp,dp,main⟩:=square_local h
  obtain ⟨S,covers⟩:=finite_levels (η:=η) dp
  refine ⟨1+S.card*K,by positivity,?_⟩
  intro n p _ _ P A data fac
  let r:=logSize n p^3/n
  have rn:0≤r:=by unfold r;rw [←rate_squared];positivity
  let μ:=sample P n
  have local_bound(b:Icc η (1-η)):
      ∃W:Rows n p→ℝ,Charge μ W (K*r) ∧
        ∀x t, |curve A t-b|≤d → (wildCDF ν t x-curve A t)^2≤W x:=by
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

end OrdinaryWildThreeHalves.EvenFit
