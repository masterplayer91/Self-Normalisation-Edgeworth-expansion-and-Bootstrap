import SelfNormalized.Section826WeightSynthesis
import SelfNormalized.Section826GramBracket
import SelfNormalized.Section825RunBound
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

/-- A deterministic pair of numerator integrals bracketing the actual
rectangle. Their scatter profiles must have spatial derivative bounds.
There is no spectral integral hypothesis. -/
def ProfileBrackets (m k : ℕ) (H D J B : ℝ) (x : Rows n p) (ν : ProbabilityMeasure ℝ)
    (b v : ℝ) : Prop :=
  ∃ g f : RankPlane p → ℂ, SmoothBand m k n H g ∧ SmoothBand m k n H f ∧
    v - B * sixthWidth x ≤ prediction volume (scatterWeight m n g) ν x ∧
    prediction volume (scatterWeight m n f) ν x ≤ v + B * sixthWidth x ∧
    (∀ z : RankPlane p, (∀ j l, |z.2 (quadraticSlot j l)| < D) →
      (bandTrial m n g z).re ≤ (movingCube x b).indicator (fun _ => (1:ℝ)) z ∧
      (movingCube x b).indicator (fun _ => (1:ℝ)) z ≤ (bandTrial m n f z).re) ∧
    (∀ z : RankPlane p, (∃ j l, D ≤ |z.2 (quadraticSlot j l)|) →
      (bandTrial m n g z).re ≤ J ∧ 1 ≤ (bandTrial m n f z).re + J)

def ProfileFit (m k : ℕ) (H D J A B : ℝ) (x : Rows n p) (η a : ℝ) (h₀ h₁ : ℝ → ℝ) : Prop :=
  ∀ (ν : ProbabilityMeasure ℝ) (r : ℝ), runPair ν r →
    let h := fun t => h₀ t + r * h₁ t
    |h a| ≤ A * tensorScale x ∧
    (∀ b ∈ Icc (η/2) (1-η/2), |h b-h a| ≤ A * tensorScale x * |b-a|) ∧
    ∀ b ∈ Icc (η/2) (1-η/2), ProfileBrackets m k H D J B x ν b (b+h b)

theorem profile_to_cube [NeZero n] (ep : 0 < η) {x : Rows n p} {h₀ h₁ : ℝ → ℝ}
    (wt : ∀ f : RankPlane p → ℂ, SmoothBand m k n H f →
      spectralWeight volume c (m * firstOrder p k) n U (scatterWeight m n f))
    (prof : ProfileFit m k H D J A B x η a h₀ h₁) :
    CubeFit c U (m * firstOrder p k) D J A B x η a h₀ h₁ := by
  intro ν r law
  obtain ⟨l,h,br⟩ := prof ν r law
  refine ⟨l,h,?_⟩
  intro b hb
  obtain ⟨g,f,hg,hf,lo,hi,inside,outside⟩ := br b hb
  have wg := wt g hg
  have wf := wt f hf
  refine cubeBrackets_of_movingCube x ν (by linarith [hb.1] : 0 < b) (by linarith [hb.2])
    wg wf lo hi ?_ ?_
  · intro z hz
    rw [scatter_synthesis hg (weight_int wg), scatter_synthesis hf (weight_int wf)]
    exact inside z hz
  intro z hz
  rw [scatter_synthesis hg (weight_int wg), scatter_synthesis hf (weight_int wf)]
  exact outside z hz

/-- Coverage transfer with pointwise moving rectangle brackets and a
fixed-order scatter derivative criterion. The remaining terms are
the design fit, the same-sample strip and the two population estimates. -/
theorem two_run_profile_bound (P : RowLaw p) (gap : liftGap P 4 b ρ) (bp : 0 < b) (ru : ρ < 1)
    (hm : momentBound P 6 M) (ep : 0 < η) (eu : η < 1/2)
    (hn : 0 ≤ H) (m k : ℕ) :
    ∃ K L C : ℝ, 0 < K ∧ 0 < L ∧ 0 < C ∧
    ∀ {D J A B : ℝ}, 0 < D → 0 ≤ J → 0 ≤ A → 0 ≤ B →
    ∀ n : ℕ, ∀ [NeZero n], ∀ a ∈ Icc η (1-η),
    ∀ (h₀ h₁ : Rows n p → ℝ → ℝ) (k₀ k₄ k₃₃ V E : ℝ),
    let Q := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
    let G := B+C+J*scatterCost p K D
    let δ := fitRadius η (A*scaleFactor K) G
    let R := cutoffCost (A*scaleFactor K) G
    let h := fun x => h₀ x a+h₁ x a
    Measurable h →
    RowApproximation n (Q.real {x | rawRank x ≤ a}-a) k₀ k₄ k₃₃ V E →
    RowApproximation n (rankMove P a h) (-k₀) (-k₄) (-k₃₃) V E →
    |coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a-a| ≤
      ((1+p*M)/δ+L+3*V+2*|k₃₃|)/(n:ℝ)^2+4*E+
      Q.real {x | (∑ i, normalizedSize x i^2) ≤ K ∧ sixthWidth x ≤ δ ∧
        ¬ProfileFit m k H D J A B x η a (h₀ x) (h₁ x)}+
      Q.real {x | |rawRank x-(a-h x)| ≤ R*sixthWidth x} := by
  obtain ⟨c,K,L,cp,kp,lp,err⟩ := two_run_fourier_bound P gap bp ru hm ep eu
  obtain ⟨U,up,wt⟩ := spectral_of_smoothBand p cp hn m k
  obtain ⟨C,cp,bd⟩ := err U up (m * firstOrder p k)
  refine ⟨K,L,C,kp,lp,cp,?_⟩
  intro D J A B dp jn an bn n inst a cent h₀ h₁ k₀ k₄ k₃₃ V E Q G δ R h meas raw move
  refine (bd dp jn an bn n a cent h₀ h₁ k₀ k₄ k₃₃ V E meas raw move).trans
    (add_le_add (add_le_add le_rfl (measureReal_mono ?_)) le_rfl)
  intro x bad
  exact ⟨bad.1, bad.2.1, fun prof => bad.2.2 (profile_to_cube ep (wt n) prof)⟩

#print axioms profile_to_cube
#print axioms two_run_profile_bound

end SelfNormalized.TwoRunBounds
end
