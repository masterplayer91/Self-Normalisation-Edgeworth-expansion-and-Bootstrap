import SelfNormalized.Section821Sieve
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {a G s η γ:ℝ} {H:Table p} {F:Matrix (Fin p) (Fin p) ℝ}

open SelfNormalized.WildCube (Parameters Data)
variable {ν:ProbabilityMeasure ℝ} {B c t Q z β:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.Experiments (maximum_le_iff)
variable {r l:ℝ}

open SelfNormalized.WildCube (signedError)

theorem projected_error (h:Parameters ν B η β M κ U u γ) (cp:0<c) (cu:c≤1/2):
    ∃L r:ℝ,0<L ∧ 0<r ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (F:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve F s∈Icc η (1-η) →
    |signedError ν n P (curve F s)| ≤
      L*(logSize n p^3/n)+intersections n P F (priceTable n P F univ s)
        (1/cubeDerivative P F s) r c s:=by
  obtain ⟨L,r,lp,rp,hp⟩:=proxy_error h cp cu
  have bn:0<sumBudget U η (exp 1):=exp_pos _
  refine ⟨L+(1+sumBudget U η (exp 1)),r,by positivity,rp,?_⟩
  intro n p _ _ P F data fac s tc
  have q:=hp n p P F data fac s tc
  have e:=screen_sieve (n:=n) (Move.design data) fac (h.lower.trans_le h.ordered)
    h.eta_pos tc (priceTable n P F univ s) (1/cubeDerivative P F s) r c
  rw [←rate_squared,add_mul,add_assoc,add_comm ((1+_)*_)]
  have y:=sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans q)
  exact y.trans (add_le_add le_rfl e)

/-- Summation is dimension-free even with an additive smoothing allowance. -/
theorem charge [NeZero n] [NeZero p] (data:dataClass P M κ U)
    (fac:∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j)
    (up:0<U) (ep:0<η) (tc:curve F s∈Icc η (1-η)) (zn:0≤z) (ln:0≤L)
    (loc:∀J:Finset (Fin p), 1≤J.card → J.card≤truncOrder (rate n p) →
      |hitDiscrepancy n P F H a r c s J| ≤ L*(rate n p)^2*
        (EvenFit.weight F s z J + (2:ℝ)^J.card*(exp (logSize n p)^J.card)⁻¹)):
    intersections n P F H a r c s ≤ L*(sumBudget U η z+exp 1)*(logSize n p^3/n):=by
  let I:=univ.filter (fun J:Finset (Fin p)=>1≤J.card ∧ J.card≤truncOrder (rate n p))
  let g:=fun J:Finset (Fin p)=>EvenFit.weight F s z J+(2:ℝ)^J.card*(exp (logSize n p)^J.card)⁻¹
  have ng(J):0≤g J:=add_nonneg (weight_nn zn _ _ _) (by positivity)
  have mc:(∑J∈I,g J)≤sumBudget U η z+exp 1:=by
    refine (sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun J _ _=>ng J)).trans ?_
    unfold g
    rw [sum_add_distrib]
    exact add_le_add (sum_cap data fac up ep zn tc) fit_subset_sum
  refine le_trans (b:=∑J∈I,L*rate n p^2*g J) (sum_le_sum ?_) ?_
  · intro J hj
    exact loc J (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2
  rw [←mul_sum,←rate_squared]
  exact (mul_le_mul_of_nonneg_left mc (by positivity:0≤L*rate n p^2)).trans_eq (by ring)

end OrdinaryWildThreeHalves.EvenFit.Moving
