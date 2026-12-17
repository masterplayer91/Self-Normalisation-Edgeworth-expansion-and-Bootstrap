import CurveBounds

/-! The first Gaussian difference has an ordinary Taylor polynomial with
coefficients independent of n, under the endpoint moment itself. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Curve
open Specification Experiments OperatorCylinder MeasureTheory Real Filter Set
open scoped BigOperators Topology Matrix
variable {p : ℕ} {κ K M q : ℝ}

theorem coeff_integrable {r : ℕ} {C : ℝ} (cp : 0 ≤ C) (P : RowLaw p)
    (mom : momentBound P q M) (rq : (r:ℝ) ≤ q) (c : Vec p → ℝ) (mc : Measurable c)
    (hc : ∀ x, |c x| ≤ C * size x ^ r) :
    Integrable c (P : Measure (Vec p)) := by
  have ig : Integrable (fun x : Vec p => 1 + ∑ j, |x j|^q) (P : Measure (Vec p)) :=
    (integrable_const _).add (integrable_finset_sum _ fun j _ => (mom j).1)
  apply (ig.const_mul C).mono' mc.aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs]
  apply (hc x).trans
  apply mul_le_mul_of_nonneg_left _ cp
  rw [← rpow_natCast]
  exact (rpow_le_rpow_of_exponent_le (show 1 ≤ size x from le_max_left ..) rq).trans
    (size_power x ((Nat.cast_nonneg r).trans rq))

def firstCoeff (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) (r : ℕ) : ℝ :=
  ∫ x, coeff (rowCurve A B) r x ∂(P : Measure (Vec p))

theorem first_constant (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p)) :
    firstCoeff P A B 0 = gaussianBoundary A B 0 := by
  have e (x : Vec p) : coeff (rowCurve A B) 0 x = gaussianBoundary A B 0 := by
    simp only [coeff,Nat.factorial_zero,Nat.cast_one,inv_one,one_mul,iteratedDeriv_zero]
    unfold rowCurve
    apply congrArg (gaussianBoundary A B)
    funext j
    cases j <;> simp
  simp [firstCoeff,e]

theorem first_difference (p s : ℕ) {δ : ℝ} (dp : 0 < δ) (d1 : δ ≤ 1) (m0 : 0 ≤ M)
    (kp : 0 < κ) (Kp : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    momentBound P (s+1+δ) M → spectralBounds P κ K →
    (∀ i j, (∑ k, A i k * A j k) = correl P i j) → ∀ B, MeasurableSet B →
      (n:ℝ) * |fd (actual P A B n) 1 0 -
          ((∑ r ∈ Finset.range (s+2), stepSize n ^ r * firstCoeff P A B r) -
           gaussianBoundary A B 0)| ≤ C / (n:ℝ)^(((s:ℝ)-1+δ)/2) := by
  obtain ⟨D,dn,hd⟩ := uniform_path p (s+1) kp Kp
  refine ⟨(1+2*((s+2:ℕ):ℝ))*D*(1+p*M),by positivity,?_⟩
  intro n hn P A mom sp fac B mb
  obtain ⟨b,eq⟩ := hd n hn P A sp fac B mb
  have rep : onePolynomial P A B s n =
      ∑ r ∈ Finset.range (s+2), stepSize n ^ r * firstCoeff P A B r := by
    unfold onePolynomial
    rw [integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro r _
      rw [integral_const_mul,eq]
      rfl
    intro r hr
    have hr' : r < s+2 := Finset.mem_range.mp hr
    have le : (r:ℝ) ≤ s+1+δ := by
      have h : (r:ℝ) ≤ s+1 := by exact_mod_cast (show r ≤ s+1 by omega)
      linarith
    exact (coeff_integrable dn P mom le _ (b.coefficients r) (b.lower r hr')).const_mul _
  rw [← rep]
  exact first_initial_taylor (by omega) dp d1 dn P A B mom b

end SelfNormalized.FixedEndpoint.Curve
#print axioms SelfNormalized.FixedEndpoint.Curve.first_difference
