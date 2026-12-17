import ShortGaussBasis
/-! Differentiating under the Gaussian integral, represented again by scalar
test integrals along any fixed direction. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder MeasureTheory Real Filter Set
open scoped BigOperators Topology Matrix ContDiff
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : Type*} {p : ℕ} {V : Set X}
variable [FiniteDimensional ℝ X]
variable {f g : Kernel ι X p}

open Metric

set_option maxHeartbeats 800000 in
theorem integral_step (B : ι → Set (Vec p)) (ho : IsOpen V)
    (hf : Controlled V f) (hg : Controlled V g) (dg : Decays V g) :
    (∀ i, ∀ t ∈ V, DifferentiableAt ℝ (testIntegral B f g i) t) ∧
    ∀ v : X, ∃ Q, Controlled V Q ∧ ∀ i, ∀ t ∈ V,
      fderiv ℝ (testIntegral B f g i) t v = testIntegral B Q g i t := by
  obtain ⟨df,hdf,df'⟩ := hf.diff
  obtain ⟨dg',hdg,dg''⟩ := hg.diff
  let Q := fun i t y => df i t y + f i t y • dg' i t y
  have hQ (v : X) : Controlled V (fun i t y => Q i t y v) := (hdf v).add (hf.mul (hdg v))
  let D := fun i t y => exp (g i t y) • Q i t y
  obtain ⟨b,bi,db⟩ := integral_derivative_bound Q hQ hg dg
  have h (i : ι) (t : X) (ht : t ∈ V) :
      HasFDerivAt (testIntegral B f g i) (∫ y in B i, D i t y) t := by
    obtain ⟨a,ai,_,ad⟩ := integrable_envelope hf dg
    obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp ho t ht
    let K := fun s y => f i s y * exp (g i s y)
    let μ := (volume : Measure (Vec p)).restrict (B i)
    have km (s : X) : Measurable (K s) := (hf.measurable i s).mul (hg.measurable i s).exp
    have fi : Integrable (K t) μ :=
      (ai.mono' (km t).aestronglyMeasurable (ae_of_all _ (ad i t ht))).restrict
    have hD : ∀ᵐ y ∂μ, ∀ s ∈ ball t r, ‖D i s y‖ ≤ b y :=
      ae_of_all _ fun y s hs => (db i s (sub hs)).2 y
    have deriv : ∀ᵐ y ∂μ, ∀ s ∈ ball t r, HasFDerivAt (fun t' => K t' y) (D i s y) s := by
      refine ae_of_all _ fun y s hs => ?_
      convert (df' i s (sub hs) y).mul (dg'' i s (sub hs) y).exp using 1
      dsimp only [D,Q]
      rw [smul_add,smul_comm (exp _),add_comm]
    have id : Integrable (D i t) μ := (db i t ht).1.restrict
    exact (hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F:=K) (F':=D i) (x₀:=t) (𝕜:=ℝ) (bound:=b) (μ:=μ) hr
      (Eventually.of_forall fun s => (km s).aestronglyMeasurable) fi
      id.aestronglyMeasurable hD bi.restrict deriv)
  refine ⟨fun i t ht => (h i t ht).differentiableAt,fun v => ⟨_,hQ v,?_⟩⟩
  intro i t ht
  have id : Integrable (D i t) ((volume : Measure (Vec p)).restrict (B i)) :=
    (db i t ht).1.restrict
  rw [(h i t ht).fderiv, ContinuousLinearMap.integral_apply id]
  unfold testIntegral
  apply integral_congr_ae; refine ae_of_all _ fun y => ?_
  change exp (g i t y) * Q i t y v = Q i t y v * exp (g i t y)
  ring

end SelfNormalized.FixedEndpoint.Short
