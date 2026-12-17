import SelfNormalized.Section835BiasBoth
import SelfNormalized.Section835Assembly
import SelfNormalized.Section835Risk
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

variable {ν : ProbabilityMeasure ℝ} {x y : Rows n p}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {M κ η c τ L Z : ℝ}

theorem exp_squares [NeZero n] [NeZero p] :
    (p:ℝ)*(2*exp (-9*logSize n p)) ≤ 4*(logSize n p^3/n) := by
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have no : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have po : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  have e : (1:ℝ) ≤ logSize n p ^3 := one_le_pow₀ (logSize_ge_one n p)
  have a : (p:ℝ) ≤ (n:ℝ)^2*p^2 :=
    le_trans (by nlinarith only [po, sq_nonneg ((p:ℝ)-1)] : (p:ℝ) ≤ (p:ℝ)^2)
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ no))
  have u : (p:ℝ) ≤ ((n^2*p^2:ℕ):ℝ)+1 := by push_cast;linarith only [a]
  refine (mul_le_mul_of_nonneg_right u (by positivity)).trans (exp_grid.trans ?_)
  rw [←mul_div_assoc]
  have pp := zero_lt_one.trans_le po
  rw [div_le_div_iff₀ (by positivity) np]
  have v : 1 ≤ logSize n p ^3*(p:ℝ)^2 := one_le_mul_of_one_le_of_one_le e (one_le_pow₀ po)
  linarith only [mul_le_mul_of_nonneg_left v np.le]

def fitBad (x : Rows n p) (D B : ℝ) : Set (Fin n → ℝ) :=
  {w | ¬∀ i, |w i| ≤ B} ∪ (scatterBad D B x ∪ meanBad D B x)

theorem fitBad_prob [NeZero n] [NeZero p] (wt : boundedWeights ν B) (x : Rows n p) :
    (Base.sample ν n).real (fitBad x (logSize n p) B) ≤ 8*(logSize n p^3/n) := by
  have ev : ∀ᵐ w ∂Base.sample ν n, ∀ i, |w i| ≤ B :=
    ae_all_iff.mpr fun i => (Base.sample_row_preserving ν i).quasiMeasurePreserving.ae wt.2.2
  have z : (Base.sample ν n).real {w | ¬(∀ i, |w i| ≤ B)} = 0 := by
    rw [measureReal_def,ae_iff.mp ev,ENNReal.toReal_zero]
  have dp := zero_lt_one.trans_le (logSize_ge_one n p)
  refine (measureReal_union_le ..).trans ?_
  rw [z,zero_add]
  refine (measureReal_union_le ..).trans ((add_le_add
    (scatter_all wt dp x) (mean_all wt dp x)).trans ?_)
  linarith only [exp_squares (n:=n) (p:=p)]

/-- Fixed-array controls needed by the two tangent tests. -/
structure Controlled (ν : ProbabilityMeasure ℝ) (x y : Rows n p)
    (I : Finset (Fin p)) (l b D B C : ℝ) : Prop where
  fit : admissibleFit x y D B
  dc : discardCost ν I y l ≤ b
  sc : ∀ j, scatterRisk x y D B j ≤ C*colRisk D x j

def jointControl (P : ProbabilityMeasure (Fin p → ℝ)) (ν : ProbabilityMeasure ℝ)
    (n : ℕ) (η c τ K L Z B C : ℝ) : Prop :=
  let D := logSize n p
  let R := D^3/n
  let r := D^3/(n:ℝ)^2
  ∃ G : Set (Rows n p), (Base.sample P n).real G ≤ Z*R ∧
  ∀ x ∉ G, ∃ E : Set (Fin n → ℝ), (Base.sample ν n).real E ≤ 18*R ∧
  ∀ (F : Matrix (Fin p) (Fin p) ℝ) (s t : ℝ),
    (∀ i j,(∑ l,F i l*F j l)=WildCountSupport.Specification.correl P i j) →
    η ≤ gaussianMaxCDF F s → gaussianMaxCDF F s ≤ 1-η →
    s-t ≤ c/√(logSize 1 p) → t ≤ s →
  ∀ (ω : Fin p → ℝ) (J : Finset (Fin p)), (∀ j,(1:ℝ)/p ≤ ω j) →
    (∀ j ∈ Jᶜ, τ ≤ r*∑ i,(x i j)^4) →
  ∀ y, (y=x ∨ ∃ w ∉ E, y=draw x w) →
    Controlled ν x y J t (L*bill R K r ω x) D B C

theorem joint_control [NeZero n] [NeZero p] {U : ℝ}
    (law : dataClass P M κ U) (wt : boundedWeights ν B) (mn : 0 ≤ M)
    (zp : 0 < Z) (rule : jointDiscard P ν n η c τ K L Z) :
    jointControl P ν n η c τ K L (Z+(9+M)) B (jointCoef M B) := by
  unfold jointControl
  intro D R r
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have d1 : 1 ≤ D := logSize_ge_one n p
  have dp := zero_lt_one.trans_le d1
  by_cases dn : D ≤ n
  · obtain ⟨G,a,g⟩ := rule
    refine ⟨G ∪ originalBad M D, (measureReal_union_le ..).trans ?_,?_⟩
    · rw [add_mul]
      refine add_le_add a ((original_prob law mn).trans ?_)
      unfold R
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ d1)) np.le
    intro x hx
    obtain ⟨E,b,e⟩ := g x (fun h => hx (Or.inl h))
    refine ⟨E ∪ fitBad x D B,(measureReal_union_le ..).trans
      ((add_le_add b (fitBad_prob wt x)).trans_eq (by unfold R D;ring)),?_⟩
    intro F s t fac low high lo ts ω J ow fail y hy
    have both := e F s t fac low high lo ts ω J ow fail
    have pad : admissibleFit x y D B ∧ discardCost ν J y t ≤ L*bill R K r ω x := by
      rcases hy with rfl|⟨w,hw,rfl⟩
      · exact ⟨Or.inl rfl,both.1⟩
      have fit : w ∉ fitBad x D B := fun i => hw (Or.inr i)
      exact ⟨Or.inr ⟨w,not_not.mp (fun h => fit (Or.inl h)),fun h => fit (Or.inr (Or.inl h)),
        fun h => fit (Or.inr (Or.inr h)),rfl⟩,both.2 w (fun h => hw (Or.inl h))⟩
    exact ⟨pad.1,pad.2,simultaneous_bias mn dp dn (fun h => hx (Or.inr h)) pad.1⟩
  · refine ⟨Set.univ,?_,fun x h => False.elim (h (Set.mem_univ _))⟩
    rw [measureReal_univ_eq_one]
    have h : 1 ≤ R := (one_le_div np).mpr ((le_of_not_ge dn).trans
      (le_self_pow₀ d1 (by decide)))
    exact one_le_mul_of_one_le_of_one_le (by linarith) h

theorem uniform_control (mn : 0 ≤ M) (kp : 0 < K) (ep : 0 < η) (eu : η < 1)
    (cn : 0 ≤ c) (tp : 0 < τ) (tu : τ ≤ 1) (bt : 1 ≤ B) :
    ∃ k L Z : ℝ, 0 < k ∧ 0 ≤ L ∧ 0 < Z ∧
      ∀ (n p : ℕ) [NeZero n] [NeZero p]
        (P : ProbabilityMeasure (Fin p → ℝ)) (ν : ProbabilityMeasure ℝ),
        dataClass P M κ K → boundedWeights ν B →
        jointControl P ν n η c τ k L Z B (jointCoef M B) := by
  obtain ⟨k,l,z,a,b,d,u⟩ := uniform_discarded (κ:=κ) mn kp ep eu cn tp tu bt
  exact ⟨k,l,z+(9+M),a,b,by positivity,fun n p _ _ P ν law wt =>
    joint_control law wt mn d (u n p P ν law wt)⟩

#print axioms uniform_control
end OrdinaryWildThreeHalves.Calibration.Endpoints
