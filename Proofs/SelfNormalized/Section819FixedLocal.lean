import SelfNormalized.Section819Selection
import SelfNormalized.Section818Uniform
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
theorem fixed_rank_crossing {N:ℝ} (h:Parameters ν B η β M κ U u γ) (nn:1≤N):
    ∃K d:ℝ,0<K ∧ 0<d ∧ d≤η/2 ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    ∃ E:Set (Rows n p), (sample P n).real E ≤ K*(logSize n p^3/n) ∧
    ∀ x∉E, ∀t:ℝ, |curve A t-curve A s|≤d →
      0<t ∧ N * |wildCDF ν t x-fixedRank P A x t| < FineStrip.boundary s x:=by
  have up:=h.lower.trans_le h.ordered
  have ep:=h.eta_pos
  let c:ℝ:=1/8
  have cp:0<c:=by unfold c;norm_num
  have np:0≤N:=zero_le_one.trans nn
  obtain ⟨d,dp,du,loc⟩:=local_interval up ep h.eta_lt
  obtain ⟨K,δ,kp,δp,_,cr⟩:=gram_rank_crossing h cp (le_refl c) (by linarith:1≤2*N)
  obtain ⟨F,fp,sel⟩:=selection_cross h cp (le_refl c) (by positivity:0≤2*N) (windowCap κ η)
  refine ⟨K+F,min d δ,by positivity,lt_min dp δp,(min_le_left ..).trans du,?_⟩
  intro n p _ _ P A data fac s cent
  obtain ⟨E,ee,out⟩:=cr n p P A data fac s cent
  have e:=sel n p P A data fac s cent
  rw [add_mul]
  refine ⟨E∪_,(measureReal_union_le ..).trans (add_le_add ee e),?_⟩
  intro x hx t ht
  have data':=Move.design data
  obtain ⟨ct,tp,near⟩:=loc p P A data' fac s cent t (ht.trans (min_le_left ..))
  have f:= (out x (fun z=>hx (Or.inl z)) t (ht.trans (min_le_right ..))).2
  have b:=(window_bound (n:=n) data' fac h.lower ep h.eta_lt ct).2.1
  have v:=remove_selection data' h.lower up A fac x b near c
  have g:2*N*|gramRank P A c x t-fixedRank P A x t|<FineStrip.boundary s x:=
    (mul_le_mul_of_nonneg_left v (by positivity)).trans_lt (not_le.mp (fun z=>hx (Or.inr z)))
  refine ⟨tp,?_⟩
  linarith only [f,g,mul_le_mul_of_nonneg_left
    (abs_sub_le (wildCDF ν t x) (gramRank P A c x t) (fixedRank P A x t)) np]

theorem fixed_rank_local (h:Parameters ν B η β M κ U u γ):
    ∃K d:ℝ,0<K ∧ 0<d ∧ d≤η/2 ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    ∃ (E:Set (Rows n p)) (W:Rows n p→ℝ),
      (sample P n).real E ≤ K*(logSize n p^3/n) ∧
      Charge (sample P n) W (K*(logSize n p^3/n)) ∧
      ∀x∉E,∀t:ℝ, |curve A t-curve A s|≤d →
        0<t ∧ |wildCDF ν t x-fixedRank P A x t| ≤W x:=by
  have up:=h.lower.trans_le h.ordered
  have ep:=h.eta_pos
  let c:ℝ:=1/8
  have cp:0<c:=by unfold c;norm_num
  obtain ⟨d,dp,du,loc⟩:=local_interval up ep h.eta_lt
  obtain ⟨K,δ,Z,z,V,Y,J,kp,δp,_,_,_,_,_,main⟩:=conditional_gram_expansion h cp (le_refl c)
  obtain ⟨F,fp,sel⟩:=selection_charge h cp (le_refl c) (windowCap κ η)
  refine ⟨K+F,min d δ,by positivity,lt_min dp δp,(min_le_left ..).trans du,?_⟩
  intro n p _ _ P A data fac s cent
  obtain ⟨E,ee,w,out⟩:=main n p P A data fac s cent
  have v:=sel n p P A data fac s cent
  have rn:0≤logSize n p^3/n:=by rw [←rate_squared]; positivity
  rw [add_mul]
  refine ⟨E,_,ee.trans (le_add_of_nonneg_right (mul_nonneg fp.le rn)),w.add v,?_⟩
  intro x hx t ht
  have data':=Move.design data
  obtain ⟨ct,tp,near⟩:=loc p P A data' fac s cent t (ht.trans (min_le_left ..))
  have f:=(out x hx t (ht.trans (min_le_right ..))).2
  have b:=(window_bound (n:=n) data' fac h.lower ep h.eta_lt ct).2.1
  exact ⟨tp,(abs_sub_le ..).trans (add_le_add f
    (remove_selection data' h.lower up A fac x b near c))⟩

end OrdinaryWildThreeHalves.EvenFit
