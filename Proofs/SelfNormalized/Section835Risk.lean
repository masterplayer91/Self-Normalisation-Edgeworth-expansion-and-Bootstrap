import SelfNormalized.Section835Joint
import SelfNormalized.Section835Shifted
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

variable {κ M η c τ L Z : ℝ} {P : ProbabilityMeasure (Fin p → ℝ)}
variable {ν : ProbabilityMeasure ℝ}

def twoLost (y : Rows n p) (J : Finset (Fin p)) (s f : ℝ)
    (z : Bool → (Fin n → ℝ) → ℝ) (N : (Fin n → ℝ) → ℝ) :=
    {w | ∃ i, ∃ j ∈ Jᶜ, s + z i w/f < component (draw y w) j + N w/f}

/-- Charge both random boundaries by one event for either fitted
array. The exception for the second fit is uniform in all boundaries. -/
theorem jointDiscard.cross (rule : jointDiscard P ν n η c τ K L Z) :
    let D := logSize n p
    let R := D^3/n
    let r := D^3/(n:ℝ)^2
    ∃ G : Set (Rows n p), (Base.sample P n).real G ≤ Z*R ∧
    ∀ x ∉ G, ∃ E : Set (Fin n → ℝ), (Base.sample ν n).real E ≤ 10*R ∧
    ∀ (F : Matrix (Fin p) (Fin p) ℝ) (s t : ℝ),
      (∀ i j,(∑ l,F i l*F j l)=WildCountSupport.Specification.correl P i j) →
      η ≤ gaussianMaxCDF F s → gaussianMaxCDF F s ≤ 1-η →
      s-t ≤ c/√(logSize 1 p) → t ≤ s →
    ∀ (ω : Fin p → ℝ) (J : Finset (Fin p)), (∀ j,(1:ℝ)/p ≤ ω j) →
      (∀ j ∈ Jᶜ, τ ≤ r*∑ i,(x i j)^4) →
    ∀ y, (y=x ∨ ∃ w ∉ E, y=draw x w) →
    ∀ (f h e : ℝ) (W : Set (Fin n → ℝ)) (z : Bool → (Fin n → ℝ) → ℝ)
        (N : (Fin n → ℝ) → ℝ), 0 < f → 3*h ≤ 2*f*(s-t) →
      (Base.sample ν n).real W ≤ e →
      (∀ w ∉ W, (∀ i, |z i w| ≤ h) ∧ |N w| ≤ h/2) →
      (Base.sample ν n).real (twoLost y J s f z N) ≤ L*bill R K r ω x + e := by
  intro D R r
  obtain ⟨G,bg,g⟩ := rule
  refine ⟨G,bg,?_⟩
  intro x hx
  obtain ⟨E,be,a⟩ := g x hx
  refine ⟨E,be,?_⟩
  intro F s t fac low high lo ts ω J ow fail y hy f h e W z N fp room we bound
  have b := a F s t fac low high lo ts ω J ow fail
  have d : discardCost ν J y t ≤ L*bill R K r ω x := by
    rcases hy with rfl | ⟨w,hw,rfl⟩
    · exact b.1
    · exact b.2 w hw
  exact charge_both d we fp z N bound room

theorem scaled_charge [NeZero n] {m : ℕ} [NeZero m] (size : m ≤ n)
    (data : dataClass P M κ B) (kn : 0 ≤ K) (ln : 0 ≤ L) (mn : 0 ≤ M)
    (dn : 0 ≤ D) (rs : D^3/(n:ℝ) ≤ 1) (g : (Fin p → ℝ) → ℝ)
    (gm : Measurable g) (cap : ∀ x, |g x| ≤ A)
    (ω : Fin p → ℝ) (ow : ∀ j, (1:ℝ)/p ≤ ω j) (ws : ∑ j,ω j ≤ C) :
    let Q := Base.rowTilt P g gm cap
    let b := bill (m:=m) (D^3/(n:ℝ)) (2*K) (D^3/(n:ℝ)^2) ω
    Integrable (fun x => L*b x) (Base.sample Q m) ∧
    (∫ x, L*b x ∂Base.sample Q m) ≤ L*(1+C*colConst (2*K) A M)*(D^3/n) := by
  intro Q b
  have mom : Moments (P:Measure (Fin p → ℝ)) M :=
    ⟨fun j => (data.1 j).1,fun j => (data.1 j).2.2.1,fun j => (data.1 j).2.2.2⟩
  have a := cubic size kn dn mn rs mom gm cap (fun j => le_trans (by positivity) (ow j)) ws
  have u : Integrable b (Base.sample Q m) := a.1
  refine ⟨u.const_mul L,?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left a.2 ln

#print axioms jointDiscard.cross
#print axioms scaled_charge
end OrdinaryWildThreeHalves.Calibration.Endpoints
