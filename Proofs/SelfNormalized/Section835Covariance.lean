import SelfNormalized.Section835Noise
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

open WildCountSupport.Specification (correl)
variable {M κ : ℝ} {P : ProbabilityMeasure (Fin p → ℝ)}
variable {ν : ProbabilityMeasure ℝ} {x y : Rows n p} {w : Fin n → ℝ}

def originalCoef (M : ℝ) := 2*(100*(2+3*M)+80000)
def productsCoef (B M : ℝ) :=
  max (originalCoef M) (2*(2*(36*16*(1+B^2)^2 + originalCoef M)+meanCoef B))

theorem control_pair [NeZero n] (data : dataClass P M κ K) (mn : 0 ≤ M) (dp : 0 < D)
    (dn : D ≤ n) (g : x ∉ originalBad M D) (u : x ∉ pairBad P M D)
    (fit : y=x ∨ ∃ w, w ∉ meanBad D B x ∧ w ∉ pairNoise D B x ∧ y=draw x w)
    (j k : Fin p) :
    D^2 * (crossTotal (centered y) j k/n-correl P j k)^2 ≤
    productsCoef B M * (colRisk D x j + colRisk D x k) := by
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have h : (crossTotal (centered x) j k - n*correl P j k)^2 ≤
      originalCoef M*D*massPair x j k := observed_pair data mn dp dn g u j k
  have mp : 0 < massPair x j k := by unfold massPair rowFourth;positivity
  have b : (crossTotal (centered y) j k - n*correl P j k)^2 ≤
      productsCoef B M*D*massPair x j k := by
    rcases fit with rfl | ⟨w,m,v,rfl⟩
    · exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left ..) dp.le) mp.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) dp.le) mp.le)
    refine pass_centering j k (refit_center dp dn m) ?_
    have a : |crossTotal (draw x w) j k - crossTotal (centered x) j k| <
        6*√(D*pairScale B x j k) := lt_of_not_ge (fun e => v ⟨j,k,e⟩)
    have q := pow_le_pow_left₀ (abs_nonneg _) a.le 2
    have pn : 0 ≤ pairScale B x j k := by unfold pairScale;positivity
    rw [sq_abs,mul_pow,sq_sqrt (by positivity)] at q
    unfold pairScale at q
    nlinarith only [h,q,sq_nonneg (crossTotal (draw x w) j k -
      2*crossTotal (centered x) j k + n*correl P j k)]
  rw [show crossTotal (centered y) j k/n-correl P j k =
    (crossTotal (centered y) j k-n*correl P j k)/n by field_simp, div_pow,←mul_div_assoc]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b (sq_nonneg D))
    (sq_nonneg (n:ℝ))).trans_eq ?_
  unfold massPair colRisk
  field_simp
  <;> ring

theorem covariance_both [NeZero n] [NeZero p] (data : dataClass P M κ K) (mn : 0 ≤ M)
    (wt : boundedWeights ν B) :
    let D := logSize n p
    ∃ G : Set (Rows n p), (Base.sample P n).real G ≤ (13+2*M)*(D^3/n) ∧
    ∀ x ∉ G, ∃ E : Set (Fin n → ℝ), (Base.sample ν n).real E ≤ 12*(D^3/n) ∧
    ∀ y, (y=x ∨ ∃ w ∉ E, y=draw x w) →
    ∀ j k, D^2*(crossTotal (centered y) j k/n-correl P j k)^2 ≤
      productsCoef B M * (colRisk D x j + colRisk D x k) := by
  intro D
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have d1 : 1 ≤ D := logSize_ge_one n p
  have dp := zero_lt_one.trans_le d1
  have dc : 1 ≤ D^3 := one_le_pow₀ d1
  by_cases dn : D ≤ n
  · refine ⟨originalBad M D ∪ pairBad P M D,(measureReal_union_le ..).trans
      ((add_le_add (original_prob data mn) (pair_prob data mn)).trans ?_),?_⟩
    · rw [←add_div,←mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ np.le
      exact (show 9+M+(4+M)=13+2*M by ring).le.trans
        (le_mul_of_one_le_right (by positivity) dc)
    intro x hx
    refine ⟨fitBad x D B ∪ pairNoise D B x,(measureReal_union_le ..).trans
      ((add_le_add (fitBad_prob wt x) (pairNoise_prob wt x)).trans ?_),?_⟩
    · change 8*(D^3/n)+4/n ≤ _
      rw [←mul_div_assoc,←add_div,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [dc]) np.le
    intro y hy j k
    refine control_pair data mn dp dn (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h)) ?_ j k
    rcases hy with e|⟨w,v,e⟩
    · exact Or.inl e
    exact Or.inr ⟨w,fun h => v (Or.inl (Or.inr (Or.inr h))),fun h => v (Or.inr h),e⟩
  · refine ⟨Set.univ,?_,fun x h => False.elim (h (Set.mem_univ _))⟩
    rw [measureReal_univ_eq_one]
    have h : 1 ≤ D^3/n := (one_le_div np).mpr ((le_of_not_ge dn).trans
      (le_self_pow₀ d1 (by decide)))
    exact one_le_mul_of_one_le_of_one_le (by linarith) h
#print axioms covariance_both
end OrdinaryWildThreeHalves.Calibration.Endpoints
