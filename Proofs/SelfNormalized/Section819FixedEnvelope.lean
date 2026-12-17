import SelfNormalized.Section819FixedBound
import SelfNormalized.Section819FixedCenter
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
theorem fixed_envelope (h:Parameters ν B η β M κ U u γ):
    ∃K d:ℝ,0<K ∧ 0<d ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    ∃W:Rows n p→ℝ, Charge (sample P n) W (K*(logSize n p^3/n)) ∧
      ∀x,∀t:ℝ, |curve A t-curve A s|≤d → |wildCDF ν t x-fixedRank P A x t| ≤W x:=by
  have up:=h.lower.trans_le h.ordered
  have ep:=h.eta_pos
  obtain ⟨d,dp,_,loc⟩:=local_interval up ep h.eta_lt
  obtain ⟨K,δ,kp,δp,_,main⟩:=fixed_rank_local h
  let z:=maskZ κ U
  let F:=maskFactor κ U (windowCap κ η)
  let B₀:=sumBudget U η z
  have fn:0≤F:=mask_factor_nn h.lower _ _
  have bn:0≤B₀:=by unfold B₀ sumBudget;positivity
  obtain ⟨L,lp,cc⟩:=mean_all h (maskZ_nn κ U) 1
  let H:=1+F*B₀
  have h1:1≤H:=le_add_of_nonneg_right (mul_nonneg fn bn)
  have hp:=zero_lt_one.trans_le h1
  refine ⟨H*(2*K)+F*L,min d δ,by positivity,lt_min dp δp,?_⟩
  intro n p _ _ P A data fac s cent
  have data':=Move.design data
  obtain ⟨E,W,ee,w,out⟩:=main n p P A data fac s cent
  obtain ⟨g,gc,large,bad⟩:=charge_bad ee w
  have a:=cc n p P A data fac s cent
  have u:=(gc.mul hp.le).add (a.mul fn)
  rw [rate_squared,←mul_assoc (2:ℝ),←mul_assoc H,←mul_assoc F,←add_mul] at u
  refine ⟨_,u,?_⟩
  intro x t ht
  by_cases hx:x∈E
  · obtain ⟨ct,_,near⟩:=loc p P A data' fac s cent t (ht.trans (min_le_left ..))
    have b:=(window_bound (n:=n) data' fac h.lower ep h.eta_lt ct).2.1
    have m:=fixed_bound data' h.lower up A fac x b near ep cent
    have v:=SelfNormalized.WildCube.wildCDF_mem ν t x
    have e:|wildCDF ν t x-curve A t|≤1:=abs_le.mpr
      ⟨by linarith [v.1,ct.2],by linarith [v.2,ct.1]⟩
    refine (abs_sub_le _ (curve A t) _).trans ?_
    rw [abs_sub_comm (curve A t)]
    have l:=le_mul_of_one_le_right hp.le (bad x hx)
    change _ ≤ H*g x+F*allWidth n P A s z 1 x
    change _ ≤ F*(B₀+allWidth n P A s z 1 x) at m
    unfold H at *
    linarith only [l,e,m]
  · exact ((out x hx t (ht.trans (min_le_right ..))).2.trans (large x)).trans
      ((le_mul_of_one_le_left (gc.nn x) h1).trans (le_add_of_nonneg_right
        (mul_nonneg fn (a.nn x))))

end OrdinaryWildThreeHalves.EvenFit
