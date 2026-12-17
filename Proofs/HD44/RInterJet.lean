import HD44.RInterAlong
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open Steps Laplace
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

namespace Exchange
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {x : V} {c : V → ℝ}
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
variable {μ : Measure Ω} {X : ι → Ω → ℝ} {H w : Ω → ℝ} {k : ℕ} {t : V → ι → ℝ}


theorem weighted_cons (e : Envelope μ X H) (hw : Measurable w) (hk : ∀ z, |w z| ≤ H z ^ k)
    (hs : ContDiffAt ℝ ∞ t x) (ht : t x ∈ domain ι) (hc : ContDiffAt ℝ ∞ c x)
    (v : V) (vs : List V) :
    jet (v::vs) (weighted μ X w c t) x =
      jet vs (weighted μ X w (along v c) t) x +
        ∑ i, jet vs (weighted μ X (insertFeature X w i) (price c t v i) t) x := by
  rw [jet,jet_near (along_weighted e hw hk hs ht hc v)]
  have g (i : ι) : ContDiffAt ℝ ∞ (weighted μ X (insertFeature X w i) (price c t v i) t) x :=
    smooth_weighted e (hw.mul (e.meas i)) (e.grow hk i) hs ht (smooth_price hc hs v i)
  simpa only [one_mul] using jet_add_sum vs (fun _ => 1)
    (smooth_weighted e hw hk hs ht (smooth_along hc v)) g

def term (X : ι → Ω → ℝ) (w : Ω → ℝ) (c : V → ℝ) (t : V → ι → ℝ)
    (vs : List V) (x : V) (z : Ω) :=
  w z * jet vs (integrand X c t z) x

theorem term_cons (hs : ContDiffAt ℝ ∞ t x) (hc : ContDiffAt ℝ ∞ c x)
    (X : ι → Ω → ℝ) (v : V) (vs : List V) :
    term X w c t (v::vs) x = fun z =>
      term X w (along v c) t vs x z +
        ∑ i,term X (insertFeature X w i) (price c t v i) t vs x z := by
  funext z
  unfold term
  rw [jet,jet_near (along_integrand hs hc X v z)]
  have g (i : ι) : ContDiffAt ℝ ∞ (integrand X (price c t v i) t z) x :=
    smooth_integrand hs (smooth_price hc hs v i) X z
  rw [jet_add_sum vs (fun i => X i z)
    (smooth_integrand hs (smooth_along hc v) X z) g,mul_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold insertFeature
  ring

theorem exchange (e : Envelope μ X H) (hw : Measurable w) (hk : ∀ z, |w z| ≤ H z ^ k)
    (hs : ContDiffAt ℝ ∞ t x) (ht : t x ∈ domain ι) (hc : ContDiffAt ℝ ∞ c x)
    (vs : List V) :
    Integrable (term X w c t vs x) μ ∧
    jet vs (weighted μ X w c t) x = ∫ z,term X w c t vs x z ∂μ := by
  induction vs generalizing w c k with
  | nil =>
    have eq : term X w c t [] x = fun z => c x * val X w (t x) z := by
      funext z
      simp only [term,jet,integrand,Laplace.val]
      ring
    rw [eq,integral_const_mul]
    exact ⟨(e.intval hw hk ht).const_mul _,rfl⟩
  | cons v vs ih =>
    obtain ⟨int₀,q₀⟩ := ih hw hk (smooth_along hc v)
    have terms := fun i => ih (w:=insertFeature X w i) (hw.mul (e.meas i)) (e.grow hk i)
      (smooth_price hc hs v i)
    have int₁ := integrable_finset_sum univ (fun i _ => (terms i).1)
    rw [term_cons hs hc,weighted_cons e hw hk hs ht hc,integral_add int₀ int₁,
      integral_finset_sum _ (fun i _ => (terms i).1),q₀]
    refine ⟨int₀.add int₁,?_⟩
    congr 1
    exact sum_congr rfl (fun i _ => (terms i).2)

end Exchange
end HD44.Six.Counts.SparseRank.Tilt.Jet
