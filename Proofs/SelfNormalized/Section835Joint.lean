import SelfNormalized.Section835Transfer
import SelfNormalized.Section835Regime
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

open Base
variable {κ M η c τ : ℝ} {P : ProbabilityMeasure (Fin p → ℝ)}
variable {ν : ProbabilityMeasure ℝ}

/-- The same exceptional sets work for both cutoffs, every accepted pattern
and all majorizing weights. No sample-selected tilt occurs here. -/
def jointDiscard (P : ProbabilityMeasure (Fin p → ℝ)) (ν : ProbabilityMeasure ℝ)
    (n : ℕ) (η c τ K L Z : ℝ) : Prop :=
  let D := logSize n p
  let R := D^3/n
  let r := D^3/(n:ℝ)^2
  ∃ G : Set (Rows n p), (Base.sample P n).real G ≤ Z*R ∧
  ∀ x ∉ G, ∃ E : Set (Fin n → ℝ), (Base.sample ν n).real E ≤ 10*R ∧
  ∀ (F : Matrix (Fin p) (Fin p) ℝ) (s t : ℝ),
    (∀ i j,(∑ l,F i l*F j l)=WildCountSupport.Specification.correl P i j) →
    η ≤ gaussianMaxCDF F s → gaussianMaxCDF F s ≤ 1-η →
    s-t ≤ c/√(logSize 1 p) → t ≤ s →
  ∀ (ω : Fin p → ℝ) (J : Finset (Fin p)), (∀ j,(1:ℝ)/p ≤ ω j) →
    (∀ j ∈ Jᶜ, τ ≤ r*∑ i,(x i j)^4) →
    discardCost ν J x t ≤ L*bill R K r ω x ∧
    ∀ w ∉ E, discardCost ν J (draw x w) t ≤ L*bill R K r ω x

theorem simultaneous_small [NeZero n] [NeZero p]
    (data : dataClass P M κ K) (kp : 0 < K)
    (ep : 0 < η) (eu : η < 1) (cn : 0 ≤ c)
    (tp : 0 < τ) (tu : τ ≤ 1) (wt : boundedWeights ν B) (bt : 1 ≤ B)
    (ho : 1 ≤ H) (small : M/H^2 ≤ 1/32)
    (m : ScalarMills (Base.sample ν n) δ C) (dp : 0 < δ) (cp : 0 ≤ C)
    (g1 : rate n p ≤ obsDecay H) (g2 : rate n p ≤ fitDecayRate B H)
    (g3 : logSize n p^3/n ≤ sampleGate (gaussA η) B H δ)
    {Z : ℝ} (z6 : 6 ≤ Z) :
    jointDiscard P ν n η c τ (fitExponent C (gaussA η) B)
      (scalarPrice C (gaussL K η c) (gaussA η) B τ) Z := by
  let D := logSize n p
  let R := D^3/n
  let r := D^3/(n:ℝ)^2
  have dn := logSize_ge_one n p
  have nd : log (n:ℝ) ≤ D := by unfold D logSize; linarith only [log_natCast_nonneg p]
  have dn' : 0 < D := zero_lt_one.trans_le dn
  have rn : 0 ≤ r := by unfold r;positivity
  have rp : 0 ≤ R := by unfold R;positivity
  obtain ⟨sz,cut,large⟩ := raw_gate dn nd dp g3
  have rs : r ≤ 1 := le_trans (le_mul_of_one_le_left rn
    (by exact_mod_cast NeZero.pos n : (1:ℝ) ≤ n)) sz
  refine ⟨{x | ¬coreData x H},(coreData_price data ho small g1).trans
      (mul_le_mul_of_nonneg_right z6 rp),?_⟩
  intro x hx
  have ok : coreData x H := not_not.mp hx
  refine ⟨firstFailure x B H,(firstFailure_bound wt ho x).trans (fitPrice_small g2),?_⟩
  intro F s t fac low high lo ts ω J ow fail
  have cb := central_actual (n:=n) data fac kp ep eu cn low high lo ts
  have h (y : Rows n p) (g : ∀ j, fittedSafe x y j D r B) :=
    sum_columns m dp cp cb rn rs sz large rp tp tu ow fail (fun j _ => g j)
  refine ⟨h x (fun j => direct_safe j dn'.le rfl cut bt (ok j)),?_⟩
  intro w hw
  have cap : ∀ i, |w i| ≤ B := not_not.mp (fun a => hw (Or.inl a))
  have good (j : Fin p) : weightOK (fun i => x i j) w H :=
    not_not.mp (fun a => hw (Or.inr ⟨j,a⟩))
  exact h (draw x w) (fun j => refitted_safe j dn'.le rfl cut cap (ok j) (good j))

/-- Uniform in n,p and in both row laws. The concentration part needs
only centered variance-one bounded multipliers. -/
theorem uniform_discarded (mn : 0 ≤ M) (kp : 0 < K) (ep : 0 < η) (eu : η < 1)
    (cn : 0 ≤ c) (tp : 0 < τ) (tu : τ ≤ 1) (bt : 1 ≤ B) :
    ∃ k L Z : ℝ, 0 < k ∧ 0 ≤ L ∧ 0 < Z ∧
      ∀ (n p : ℕ) [NeZero n] [NeZero p]
        (P : ProbabilityMeasure (Fin p → ℝ)) (ν : ProbabilityMeasure ℝ),
        dataClass P M κ K → boundedWeights ν B → jointDiscard P ν n η c τ k L Z := by
  let H := 32*(1+M)
  have ho : 1 ≤ H := by unfold H;linarith
  have hp := zero_lt_one.trans_le ho
  have sm : M/H^2 ≤ 1/32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    unfold H;nlinarith only [mn,sq_nonneg M]
  obtain ⟨δ,C,dp,cp,all⟩ := actual_mills bt
  let A := gaussA η
  let L := gaussL K η c
  let b := min (obsDecay H) (fitDecayRate B H)
  let σ := min (b^2) (sampleGate A B H δ)
  have bp : 0 < b := by unfold b obsDecay fitDecayRate;positivity
  have sp : 0 < σ := lt_min (by positivity) gate_pos
  have an : 0 ≤ A := by unfold A gaussA cHeight;positivity
  have ln : 0 ≤ L := by
    have e := normalTailConstant_pos
    unfold L gaussL cMass;positivity
  let Z := 6+1/σ
  have z6 : 6 ≤ Z := le_add_of_nonneg_right (by positivity)
  have z0 : 0 < Z := by unfold Z;positivity
  have pos : 0 ≤ scalarPrice C L A B τ := mul_nonneg (positive_multiplier cp ln)
    (by have h : 0 < fitExponent C A B := positive_exponent an;positivity)
  refine ⟨fitExponent C A B, scalarPrice C L A B τ,Z,positive_exponent an,pos,z0,?_⟩
  intro n p _ _ P ν data wt
  by_cases h : logSize n p ^3/n ≤ σ
  · have u : rate n p ≤ b := le_of_sq_le_sq
      ((rate_squared (n:=n) (p:=p)).le.trans (h.trans (min_le_left ..))) bp.le
    exact simultaneous_small data kp ep eu cn tp tu wt bt ho sm (all ν wt n) dp cp
      (u.trans (min_le_left ..)) (u.trans (min_le_right ..)) (h.trans (min_le_right ..)) z6
  · refine ⟨Set.univ,?_,fun x hx => False.elim (hx (Set.mem_univ _))⟩
    rw [measureReal_univ_eq_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_of_not_ge h) z0.le)
    unfold Z;rw [add_mul,one_div,inv_mul_cancel₀ sp.ne'];linarith only [sp]

#print axioms uniform_discarded
end OrdinaryWildThreeHalves.Calibration.Endpoints
