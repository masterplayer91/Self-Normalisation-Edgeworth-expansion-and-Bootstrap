import HD44.RInterLinear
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


def weighted (μ : Measure Ω) (X : ι → Ω → ℝ) (w : Ω → ℝ) (c : V → ℝ)
    (t : V → ι → ℝ) (y : V) :=
  c y * Laplace.transform μ X w (t y)

def integrand (X : ι → Ω → ℝ) (c : V → ℝ) (t : V → ι → ℝ)
    (z : Ω) (y : V) :=
  c y * exp (lin X z (t y))

def insertFeature (X : ι → Ω → ℝ) (w : Ω → ℝ) (i : ι) (z : Ω) := w z * X i z

lemma smooth_weighted (e : Envelope μ X H) (hw : Measurable w) (hk : ∀ z,|w z| ≤ H z ^ k)
    (hs : ContDiffAt ℝ ∞ t x) (ht : t x ∈ domain ι) (hc : ContDiffAt ℝ ∞ c x) :
    ContDiffAt ℝ ∞ (weighted μ X w c t) x :=
  hc.mul ((e.smooth hw hk ht).comp x hs)

lemma smooth_integrand (hs : ContDiffAt ℝ ∞ t x) (hc : ContDiffAt ℝ ∞ c x)
    (X : ι → Ω → ℝ) (z : Ω) : ContDiffAt ℝ ∞ (integrand X c t z) x :=
  hc.mul (((lin X z).contDiff.contDiffAt.comp x hs).exp)

theorem along_weighted (e : Envelope μ X H) (hw : Measurable w) (hk : ∀ z, |w z| ≤ H z ^ k)
    (hs : ContDiffAt ℝ ∞ t x) (ht : t x ∈ domain ι) (hc : ContDiffAt ℝ ∞ c x)
    (v : V) :
    along v (weighted μ X w c t) =ᶠ[𝓝 x]
      (fun y => weighted μ X w (along v c) t y +
        ∑ i,(1:ℝ) * weighted μ X (insertFeature X w i) (price c t v i) t y) := by
  filter_upwards [diff_near hc,diff_pi hs,hs.continuousAt.eventually
    ((domain_open ι).eventually_mem ht)] with y dc dt hy
  have h := dc.hasFDerivAt.mul ((e.deriv hw hk hy).comp y dt.hasFDerivAt)
  change fderiv ℝ (fun u => c u * (Laplace.transform μ X w ∘ t) u) y v = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.sum_apply,
    smul_eq_mul, Function.comp_apply,weighted,along,coord,ContinuousLinearMap.proj_apply,
    insertFeature,price,one_mul,mul_sum]
  rw [add_comm]
  congr 1
  · ring
  apply sum_congr rfl
  intro i _
  unfold insertFeature
  ring

theorem along_integrand (hs : ContDiffAt ℝ ∞ t x) (hc : ContDiffAt ℝ ∞ c x)
    (X : ι → Ω → ℝ) (v : V) (z : Ω) :
    along v (integrand X c t z) =ᶠ[𝓝 x] (fun y =>
      integrand X (along v c) t z y + ∑ i,X i z * integrand X (price c t v i) t z y) := by
  filter_upwards [diff_near hc,diff_pi hs] with y dc dt
  have h := dc.hasFDerivAt.mul (((lin X z).hasFDerivAt.comp y dt.hasFDerivAt).exp)
  change fderiv ℝ (fun u => c u * exp ((lin X z ∘ t) u)) y v = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul,Function.comp_apply,integrand,along,
    lin_eval,price,mul_sum]
  ring_nf

end Exchange
end HD44.Six.Counts.SparseRank.Tilt.Jet
