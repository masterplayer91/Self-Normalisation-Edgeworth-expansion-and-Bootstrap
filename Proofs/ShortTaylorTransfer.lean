import ShortTaylorScaled
/-! Transfer from a uniform moving-density bound to the true Gaussian residual. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments OperatorCylinder MeasureTheory Real Filter Set ProbabilityTheory
open GaussianOrthant (bil)
open Curve (Datum Z normalizer_uniform qnonneg)
open Short (index base coord splitL boundL)
open scoped BigOperators Topology Matrix ContDiff
variable {p s k n m : ℕ} {κ K : ℝ}

def DensityRegInput (p s : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ {C' : ℝ}, 0 ≤ C' → ∀ f : Vec p → ℝ, ContDiff ℝ (↑(3*s:ℕ)) f →
    (∀ k ≤ 3*s, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C' * exp (-‖x‖)) →
    ∀ B : Set (Vec p), MeasurableSet B → ∀ w : State p,
      Reg (3*s) (C*C'*(1+‖w.1‖)^(3*s))
        (fun u => ∫ z, f z * accept Shield.denom B (cap s u + w + (z,0)))

theorem gaussian_reg_transfer (p s : ℕ) {κ K : ℝ} (kp : 0 < κ) (Kp : 0 < K) (regular : DensityRegInput p s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
      spectralBounds P κ K → (∀ i j, (∑ l,A i l * A j l) = correl P i j) →
      ∀ B : Set (Vec p), MeasurableSet B → ∀ n m : ℕ, 0 < n → n ≤ 4*m → m ≤ n →
      ∀ w : State p, Reg (3*s) (C*(1+‖w.1‖)^(3*s))
        (fun u => ∫ z, accept Shield.denom B (cap s u + w + gaussianPart A n m z) ∂stdLaw p) := by
  obtain ⟨C,cn,conditional⟩ := regular
  have k4 : 0 < κ/4 := by positivity
  obtain ⟨T,tn,law⟩ := Hermite.density_bound p (3*s) k4 Kp
  refine ⟨C*T,mul_nonneg cn tn,?_⟩
  intro P A sp fac B mb n m np mn nm w
  let d := Hermite.scaledDatum P A kp Kp sp fac np mn nm
  have eq : d.A = Hermite.scaled A n m := rfl
  have reg := conditional tn (Hermite.density d) (law d).1 (law d).2 B mb
    (Hermite.shiftVertical n m w)
  have e : (Hermite.shiftVertical n m w).1 = w.1 := add_zero w.1
  rw [e] at reg
  simp_rw [fun u => Hermite.gaussian_swap d A eq B mb w (cap s u)]
  exact reg

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.gaussian_reg_transfer
