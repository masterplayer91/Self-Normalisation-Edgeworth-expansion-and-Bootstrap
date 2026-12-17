import SelfNormalized.Section835Covariance
import SelfNormalized.Section835Three
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

open WildCountSupport.Specification (correl)
variable {M κ η c τ : ℝ}

/-- The shared original-sample exception and the shared refit exception
are fixed before selecting the threshold, coordinates or weights. -/
theorem uniform_arrays (mn : 0 ≤ M) (kp : 0 < K) (ep : 0 < η) (eu : η < 1)
    (cn : 0 ≤ c) (tp : 0 < τ) (tu : τ ≤ 1) (bt : 1 ≤ B) :
    ∃ k L Z : ℝ, 0 < k ∧ 0 ≤ L ∧ 0 < Z ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p]
      (P : ProbabilityMeasure (Fin p → ℝ)) (ν : ProbabilityMeasure ℝ),
      dataClass P M κ K → boundedWeights ν B →
    let D := logSize n p
    let R := D^3/n
    let r := D^3/(n:ℝ)^2
    ∃ G : Set (Rows n p), (Base.sample P n).real G ≤ Z*R ∧
    ∀ x ∉ G, ∃ E : Set (Fin n → ℝ), (Base.sample ν n).real E ≤ 22*R ∧
    ∀ y, (y=x ∨ ∃ w ∉ E, y=draw x w) →
      (∀ j l, D^2*(crossTotal (centered y) j l/n-correl P j l)^2 ≤
        productsCoef B M * (colRisk D x j + colRisk D x l)) ∧
      (∃ V : Set (Fin n → ℝ), (Base.sample ν n).real V ≤ 4*R ∧
        ∀ v ∉ V, ∀ j, D^2*(squares y v j - 1)^2 ≤ jointCoef M B*colRisk D x j) ∧
      (∀ (F : Matrix (Fin p) (Fin p) ℝ) (s t : ℝ),
        (∀ i j,(∑ l,F i l*F j l)=correl P i j) →
        η ≤ gaussianMaxCDF F s → gaussianMaxCDF F s ≤ 1-η →
        s-t ≤ c/√(logSize 1 p) → t ≤ s →
        ∀ (ω : Fin p → ℝ) (J : Finset (Fin p)), (∀ j,(1:ℝ)/p ≤ ω j) →
        (∀ j ∈ Jᶜ, τ ≤ r*∑ i,(x i j)^4) →
        Controlled ν x y J t (L*bill R k r ω x) D B (jointCoef M B)) := by
  obtain ⟨k,L,Z,hk,hl,hz,u⟩ := uniform_discarded (κ:=κ) mn kp ep eu cn tp tu bt
  refine ⟨k,L,Z+(13+2*M),hk,hl,by positivity,?_⟩
  intro n p _ _ P ν law wt D R r
  have d1 : 1 ≤ D := logSize_ge_one n p
  have dp := zero_lt_one.trans_le d1
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have dc : 1 ≤ D^3 := one_le_pow₀ d1
  by_cases dn : D ≤ n
  · obtain ⟨G,pg,fg⟩ := u n p P ν law wt
    refine ⟨G ∪ (originalBad M D ∪ pairBad P M D),(measureReal_union_le ..).trans ?_,?_⟩
    · rw [add_mul]
      refine add_le_add pg ((measureReal_union_le ..).trans
        ((add_le_add (original_prob law mn) (pair_prob law mn)).trans ?_))
      unfold R
      rw [←add_div,←mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ np.le
      exact (show 9+M+(4+M)=13+2*M by ring).le.trans
        (le_mul_of_one_le_right (by positivity) dc)
    intro x hx
    have g : x ∉ originalBad M D := fun h => hx (Or.inr (Or.inl h))
    have a : x ∉ pairBad P M D := fun h => hx (Or.inr (Or.inr h))
    obtain ⟨E,pe,fe⟩ := fg x (fun h => hx (Or.inl h))
    refine ⟨E ∪ (fitBad x D B ∪ pairNoise D B x),(measureReal_union_le ..).trans
      ((add_le_add pe ((measureReal_union_le ..).trans (add_le_add
        (fitBad_prob wt x) (pairNoise_prob wt x)))).trans ?_),?_⟩
    · have h : 4/(n:ℝ) ≤ 4*R := by
        unfold R
        rw [←mul_div_assoc]
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by norm_num) dc) np.le
      change 10*R+(8*R+4/n) ≤ 22*R
      linarith only [h]
    intro y hy
    have fit : admissibleFit x y D B := by
      rcases hy with rfl|⟨w,hw,rfl⟩
      · exact Or.inl rfl
      have ok : w ∉ fitBad x D B := fun t => hw (Or.inr (Or.inl t))
      exact Or.inr ⟨w,not_not.mp (fun h => ok (Or.inl h)),fun h => ok (Or.inr (Or.inl h)),
        fun h => ok (Or.inr (Or.inr h)),rfl⟩
    refine ⟨control_pair law mn dp dn g a ?_,⟨scatterBad D B y,
      (scatter_all wt dp y).trans exp_squares, fun v hv j => simultaneous_squares mn dp dn g fit hv j⟩,?_⟩
    · rcases hy with e|⟨w,v,e⟩
      · exact Or.inl e
      exact Or.inr ⟨w,fun h => v (Or.inr (Or.inl (Or.inr (Or.inr h)))),
        fun h => v (Or.inr (Or.inr h)),e⟩
    intro F s t fac low high lo ts ω J ow fail
    refine ⟨fit,?_,simultaneous_bias mn dp dn g fit⟩
    have b := fe F s t fac low high lo ts ω J ow fail
    rcases hy with rfl|⟨w,hw,rfl⟩
    · exact b.1
    exact b.2 w (fun h => hw (Or.inl h))
  · refine ⟨Set.univ,?_,fun x h => False.elim (h (Set.mem_univ _))⟩
    rw [measureReal_univ_eq_one]
    have h : 1 ≤ R := (one_le_div np).mpr ((le_of_not_ge dn).trans
      (le_self_pow₀ d1 (by decide)))
    exact one_le_mul_of_one_le_of_one_le (by linarith) h

#print axioms uniform_arrays
end OrdinaryWildThreeHalves.Calibration.Endpoints
