import SelfNormalized.Section820PriceMom
import SelfNormalized.Section819FixedMSE
import SelfNormalized.Section819NoSwitch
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



/-- On data where the two decisions differ, the absolute linear response
at the observed maximum must dominate its distance from the reference
cutoff, except for a uniformly cubic probability. The response table is
computed from the population covariance, with no data-dependent mask. -/
theorem changed_linear (h:Parameters ν B η β M κ U u γ):
    ∃K N d:ℝ,0<K ∧ 1≤N ∧ 0<d ∧ d≤η/2 ∧
    ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀a∈Icc η (1-η),
    ∃E:Set (Rows n p), (sample P n).real E ≤ K*(logSize n p^3/n) ∧
    ∀x∉E, x∈changed ν a (factorRadius A a) →
      let m:=maximum .absolute x
      |curve A m-a|≤d ∧
      FineStrip.boundary (factorRadius A a) x ≤ N*|contraction
        (priceTable n P A Finset.univ m) (gramDiff P x)|:=by
  have ep:=h.eta_pos
  obtain ⟨N,n1,iv⟩:=radius_comparison (h.lower.trans_le h.ordered) ep h.eta_lt
  obtain ⟨K,d₁,kp,dp₁,du₁,cross⟩:=fixed_rank_crossing h (by linarith:1≤2*N)
  obtain ⟨C,d₂,cp,dp₂,second⟩:=square_local h
  let d:=min d₁ d₂
  have dp:0<d:=lt_min dp₁ dp₂
  have du:d≤η/2:=(min_le_left ..).trans du₁
  refine ⟨K+C/d^2,2*N,d,by positivity,by linarith,dp,du,?_⟩
  intro n p _ _ P A data fac a ha
  let s:=factorRadius A a
  have hit:curve A s=a:=reference_level P A data.std fac ep ha
  have sc:curve A s∈Icc η (1-η):=by rw [hit];exact ha
  obtain ⟨E,ee,out⟩:=cross n p P A data fac s sc
  obtain ⟨W,w,est⟩:=second n p P A data fac s sc
  let H:={x|d^2≤W x}
  refine ⟨E∪H, (measureReal_union_le ..).trans
    ((add_le_add ee (w.large (by positivity:0<d^2))).trans_eq (by ring)),?_⟩
  simp only [hit] at out est
  intro x hx bad m
  have ex:x∉E:=fun e=>hx (Or.inl e)
  have wx:W x<d^2:=lt_of_not_ge (fun e=>hx (Or.inr e))
  have f(t:ℝ)(ht:|curve A t-a|≤d):0<t ∧ |wildCDF ν t x-curve A t|<d:=by
    have i:=(est x t (ht.trans (min_le_right ..))).trans_lt wx
    exact ⟨(out x ex t (ht.trans (min_le_left ..))).1, by
      nlinarith only [sq_abs (wildCDF ν t x-curve A t),i,dp]⟩
  have near:|curve A m-a|≤d:=switch_near data.std fac ep ha hit dp du x bad f
  have inv:=iv p P A (Move.design data) fac s sc m (by rw [hit];exact near.trans du)
  rw [hit] at inv
  have u₀:=(out x ex m (near.trans (min_le_left ..))).2
  have mp:0<m:=(f m near).1
  have z:=switch_at_max h.weights.1 A (ep.trans_le ha.1)
    (by linarith only [ha.2,ep]:a<1) hit x bad mp
  have y:=z.trans (abs_sub_le _ (fixedRank P A x m) _)
  have v:=inv.trans (mul_le_mul_of_nonneg_left y (zero_le_one.trans n1))
  refine ⟨near,?_⟩
  change 2*N*|wildCDF ν m x-fixedRank P A x m|<rootDim p*|m-s| at u₀
  rw [fixedRank,add_sub_cancel_left] at v
  unfold fixedRank at u₀
  change rootDim p*|m-s|≤_
  linarith only [v,u₀]

end OrdinaryWildThreeHalves.EvenFit
