import SelfNormalized.Section826WeightApprox
import SelfNormalized.Section826WeightCompact
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound)

variable [NeZero p] {c U D J A B b ρ M η : ℝ}


variable {T K C : ℝ}


theorem approx_profile_failure [NeZero n] (P : RowLaw p) (ep : 0 < η)
    (kn : 0 ≤ K) (dp : 0 < D) (jn : 0 ≤ J) (an : 0 ≤ A) (tn : 0 ≤ T)
    (wt : ∀ f : RankPlane p → ℂ, SmoothBand m k n H f →
      spectralWeight volume c (m * firstOrder p k) n U (scatterWeight m n f))
    (a B C δ : ℝ) (h₀ h₁ : Rows n p → ℝ → ℝ) :
    let Q := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
    Q.real {x | sixthWidth x ≤ δ ∧ ¬RankExpansion x η a (sixthWidth x)
      (A*scaleFactor K) (B+T+C+J*scatterCost p K D) (h₀ x) (h₁ x)} ≤
      (Q.real {x | K ≤ ∑ i, normalizedSize x i^2}+
       Q.real {x | ¬thirdRegular c C U (m * firstOrder p k) x})+
      Q.real {x | (∑ i, normalizedSize x i^2) ≤ K ∧ sixthWidth x ≤ δ ∧
        ¬ApproxProfileFit m k H D J A B T x η a (h₀ x) (h₁ x)} := by
  intro Q
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le ..).trans
    (add_le_add (measureReal_union_le ..) le_rfl))
  intro x bad
  by_cases big : K ≤ ∑ i, normalizedSize x i^2
  · exact Or.inl (Or.inl big)
  by_cases good : thirdRegular c C U (m * firstOrder p k) x
  · have sz := (lt_of_not_ge big).le
    exact Or.inr ⟨sz,bad.1,fun fit => bad.2 (approx_profile_to_rank ep kn dp jn an tn sz good wt fit)⟩
  exact Or.inl (Or.inr good)

/-- The pointwise error T/n² in the local rectangle brackets is absorbed
in the deterministic expansion radius. The interpolation constant C does
not depend on T or on the profiles. -/
theorem two_run_approx_profile_bound (P : RowLaw p) (gap : liftGap P 4 b ρ) (bp : 0 < b) (ru : ρ < 1)
    (hm : momentBound P 6 M) (ep : 0 < η) (eu : η < 1/2)
    (hn : 0 ≤ H) (m k : ℕ) :
    ∃ K L C : ℝ, 0 < K ∧ 0 < L ∧ 0 < C ∧
    ∀ {D J A B T : ℝ}, 0 < D → 0 ≤ J → 0 ≤ A → 0 ≤ B → 0 ≤ T →
    ∀ n : ℕ, ∀ [NeZero n], ∀ a ∈ Icc η (1-η),
    ∀ (h₀ h₁ : Rows n p → ℝ → ℝ) (k₀ k₄ k₃₃ V E : ℝ),
    let Q := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
    let G := B+T+C+J*scatterCost p K D
    let δ := fitRadius η (A*scaleFactor K) G
    let R := cutoffCost (A*scaleFactor K) G
    let h := fun x => h₀ x a+h₁ x a
    Measurable h →
    RowApproximation n (Q.real {x | rawRank x ≤ a}-a) k₀ k₄ k₃₃ V E →
    RowApproximation n (rankMove P a h) (-k₀) (-k₄) (-k₃₃) V E →
    |coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a-a| ≤
      ((1+p*M)/δ+L+3*V+2*|k₃₃|)/(n:ℝ)^2+4*E+
      Q.real {x | (∑ i, normalizedSize x i^2) ≤ K ∧ sixthWidth x ≤ δ ∧
        ¬ApproxProfileFit m k H D J A B T x η a (h₀ x) (h₁ x)}+
      Q.real {x | |rawRank x-(a-h x)| ≤ R*sixthWidth x} := by
  obtain ⟨K,L,kp,lp,high⟩ := size_upper_rate P M hm
  obtain ⟨c,Z,cp,zp,err⟩ := third_order_expansion P gap bp ru hm
  obtain ⟨U,up,wt⟩ := spectral_of_smoothBand p cp hn m k
  obtain ⟨C,cp,exc⟩ := err U up (m * firstOrder p k)
  refine ⟨K,L+Z,C,kp,by positivity,cp,?_⟩
  intro D J A B T dp jn an bn tn n inst a cent h₀ h₁ k₀ k₄ k₃₃ V E Q G δ R h meas raw move
  have gn : 0 ≤ G := add_nonneg (add_nonneg (add_nonneg bn tn) cp.le)
    (mul_nonneg jn (scatterCost_nn p kp.le D))
  have bound := (approx_profile_failure P ep kp.le dp jn an tn (wt n) a B C δ h₀ h₁).trans
    (add_le_add (add_le_add (high n) (exc n)) le_rfl)
  have comp := two_run_comparison P M hm ep eu cent
    (mul_nonneg an (scaleFactor_pos kp.le).le) gn h₀ h₁
  have pop := bias_of_rows P a h meas raw move
  refine (abs_sub_le _ _ _).trans ((add_le_add comp pop).trans ?_)
  refine (add_le_add (add_le_add (add_le_add le_rfl bound) le_rfl) le_rfl).trans_eq ?_
  unfold δ R h Q G
  ring

#print axioms two_run_approx_profile_bound

end SelfNormalized.TwoRunBounds
end
