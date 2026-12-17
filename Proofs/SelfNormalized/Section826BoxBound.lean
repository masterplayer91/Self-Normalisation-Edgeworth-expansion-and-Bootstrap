import SelfNormalized.Section826BoxFit
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound)
variable [NeZero p] {b ρ M η : ℝ}

/-- The lower and upper trials and their errors use a common kernel chosen
before observing the sample, the level, and the two coefficient functions. -/
theorem two_run_box_bound (P : RowLaw p) (gap : liftGap P 4 b ρ) (bp : 0 < b) (ru : ρ < 1)
    (hm : momentBound P 6 M) (ep : 0 < η) (eu : η < 1/2)
    (hn : 0 ≤ H) (k : ℕ) :
    ∃ K L C T : ℝ, 0 < K ∧ 0 < L ∧ 0 < C ∧ 0 < T ∧
    ∀ n : ℕ, ∀ [NeZero n], ∃ w : NumSpace p → ℂ, Continuous w ∧ (∀s,‖w s‖≤1) ∧
    ∀ {D A B : ℝ}, 0 < D → 0 ≤ A → 0 ≤ B →
    ∀ a ∈ Icc η (1-η),
    ∀ (h₀ h₁ : Rows n p → ℝ → ℝ) (k₀ k₄ k₃₃ V E : ℝ),
    let Q := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
    let G := B+T+C+1*scatterCost p K D
    let δ := fitRadius η (A*scaleFactor K) G
    let R := cutoffCost (A*scaleFactor K) G
    let h := fun x => h₀ x a+h₁ x a
    Measurable h →
    RowApproximation n (Q.real {x | rawRank x ≤ a}-a) k₀ k₄ k₃₃ V E →
    RowApproximation n (rankMove P a h) (-k₀) (-k₄) (-k₃₃) V E →
    |coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a-a| ≤
      ((1+p*M)/δ+L+3*V+2*|k₃₃|)/(n:ℝ)^2+4*E+
      Q.real {x | (∑ i, normalizedSize x i^2) ≤ K ∧ sixthWidth x ≤ δ ∧
        ¬BoxFit w k H D A B x η a (h₀ x) (h₁ x)}+
      Q.real {x | |rawRank x-(a-h x)| ≤ R*sixthWidth x} := by
  obtain ⟨K,L,C,kp,lp,cp,h⟩:=two_run_approx_profile_bound P gap bp ru hm ep eu hn 4 k
  obtain ⟨T,tp,t⟩:=kernel_exists p
  refine ⟨K,L,C,T,kp,lp,cp,tp,?_⟩
  intro n _
  obtain ⟨w,Mol,q⟩:=t n (NeZero.pos _)
  refine ⟨w,q.wc,q.bd,?_⟩
  intro D A B dp an bn a cent h₀ h₁ k₀ k₄ k₃₃ V E Q G δ R h' meas raw move
  have g:=h (J:=1) dp zero_le_one an bn tp.le n a cent h₀ h₁ k₀ k₄ k₃₃ V E meas raw move
  refine g.trans (add_le_add (add_le_add le_rfl (measureReal_mono ?_)) le_rfl)
  intro x hx
  exact ⟨hx.1,hx.2.1,fun l=>hx.2.2 (fit_to_profile q tp.le l)⟩

#print axioms two_run_box_bound

end SelfNormalized.TwoRunBounds
end
