import SelfNormalized.Section821Equivalent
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

/-- Take the signed difference after combining the two tails. -/
def lawDifferenceAt (n:ℕ) (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (X:Rows n p→Vec p) (s:ℝ) (J:Finset (Fin p)) :=
  (sample P n).real (exceed X J s) - EvenFit.weight F s 1 J

def lawDistance (n:ℕ) (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (X:Rows n p→Vec p) (s:ℝ) :=
  ∑J∈univ.filter (fun J:Finset (Fin p)=>1≤J.card ∧ J.card≤truncOrder (rate n p)),
    |lawDifferenceAt n P F X s J|

theorem sum_sieve [NeZero n] [NeZero p] (data:dataClass P M κ U)
    (fac:∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j)
    (up:0<U) (ep:0<η) (tc:curve F s∈Icc η (1-η)) (X:Rows n p→Vec p) (xm:∀j,Measurable (fun x=>X x j)):
    |maskCDF (sample P n) univ X s-curve F s| ≤ lawDistance n P F X s +
       (1+sumBudget U η (exp 1))*rate n p^2:=by
  let Y:=atoms (sample P n) (maskPattern univ X s)
  let Z:=gaussMask F univ s
  have yy:Y ∅=maskCDF (sample P n) univ X s:=mask_atom_empty _ _ _ _
  have zz:Z ∅=curve F s:=by rw [TwoSided.cube_eq];exact mask_atom_empty _ _ _ _
  have sp:=radius_nonneg F ep tc
  have bp:0≤sumBudget U η (exp 1):=
    le_trans (sum_nonneg (fun _ _=>weight_nn (exp_pos _).le _ _ _))
      (sum_cap data fac up ep (exp_pos 1).le tc)
  by_cases ru:rate n p≤1
  · let m:=truncOrder (rate n p)
    have rp:=positive_rate n p
    have mp:1≤m:=(order_drop rp ru).1
    have e:=finite_sieve Y Z (fun _=>measureReal_nonneg) (fun _=>measureReal_nonneg) (m-1)
    rw [yy,zz,show m-1+1=m by omega] at e
    refine e.trans (add_le_add ?_ ((last_weight data fac up ep tc rp ru).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))))
    let f:=fun J=>|intersection Y J-intersection Z J|
    have u₀:intersection Y ∅=1:=by
      unfold Y
      rw [mask_atoms _ _ _ (xm)]
      simp [maskMass,exceed]
    have v₀:intersection Z ∅=1:=by
      have q(j:Fin p):Measurable (fun x=>modulus (correlatedObservation F) x j):=by
        unfold modulus correlatedObservation;fun_prop
      unfold Z gaussMask
      rw [mask_atoms _ _ _ q]
      simp [maskMass,exceed]
    have z₀:f ∅=0:=by simp only [f,u₀,v₀,sub_self,abs_zero]
    apply (filtered_sieve_levels mp f z₀).le.trans
    apply sum_le_sum
    intro J _
    unfold f Y Z
    rw [mask_atoms _ _ _ (xm),mask_gauss _ _ sp,if_pos (Finset.subset_univ J)]
    simp only [maskMass,if_pos (Finset.subset_univ J),lawDifferenceAt,le_refl]
  · have y₁:Y ∅≤1:=measureReal_le_one
    have y₀:0≤Y ∅:=measureReal_nonneg
    have z₁:Z ∅≤1:=measureReal_le_one
    have z₀:0≤Z ∅:=measureReal_nonneg
    rw [←yy,←zz]
    refine le_trans (b:=1) (abs_le.mpr ⟨by linarith only [y₀,z₁],by linarith only [y₁,z₀]⟩) ?_
    have h:1≤rate n p^2:=one_le_pow₀ (by linarith)
    exact le_add_of_nonneg_of_le (sum_nonneg (fun _ _=>abs_nonneg _))
      (h.trans (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right bp)))

/-- Summation is dimension-free even with an additive smoothing allowance. -/
theorem sum_charge_local {X:Rows n p→Vec p} [NeZero n] [NeZero p] (data:dataClass P M κ U)
    (fac:∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j)
    (up:0<U) (ep:0<η) (tc:curve F s∈Icc η (1-η)) (zn:0≤z) (ln:0≤L)
    (loc:∀J:Finset (Fin p), 1≤J.card → J.card≤truncOrder (rate n p) →
      |lawDifferenceAt n P F X s J| ≤ L*(rate n p)^2*
        (EvenFit.weight F s z J + (2:ℝ)^J.card*(exp (logSize n p)^J.card)⁻¹)):
    lawDistance n P F X s ≤ L*(sumBudget U η z+exp 1)*(logSize n p^3/n):=by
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
