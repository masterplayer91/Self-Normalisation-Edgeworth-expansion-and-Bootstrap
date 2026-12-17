import ShortGaussFamily
import ShortGaussChart
/-! Uniform mixed derivatives of the Gaussian boundary probability for r switched rows. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder MeasureTheory Real Filter Set
open scoped BigOperators Topology Matrix ContDiff

open Curve (Datum Z normalizer_uniform modelDatum)
open GaussianOrthant (bil)
variable {p r : ℕ} {κ K : ℝ}

theorem shift_bd (t : E r p) (ht : t ∈ U) (j : Fin p) :
    |shift t j| ≤ 4*(r:ℝ) := by
  have zz : (1:ℝ)/2 ≤ √(residual t) := by
    apply (le_sqrt (by norm_num) (by linarith [res_lower t ht])).mpr
    linarith [res_lower t ht]
  have bd : |∑ i, (t i).2 j| ≤ r*(2:ℝ) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (g:=fun _ => (2:ℝ)) (fun i _ => (ht.2 i j).le)).trans_eq
    simp
  have z : 0 < √(residual t) := by linarith
  rw [shift,abs_div,abs_of_pos z,div_le_iff₀ z]
  linarith [mul_le_mul_of_nonneg_left zz (Nat.cast_nonneg r : 0 ≤ (r:ℝ))]

theorem exponent_decay (Kp : 0 < K) : Decays (p:=p) U (exponent (r:=r) (κ:=κ) (K:=K)) := by
  have lp : 0 < K⁻¹ := inv_pos.mpr Kp
  let D := 2*(4*(r:ℝ))^2
  refine ⟨K⁻¹/4, K⁻¹*(p*D)/4, by positivity, ?_⟩
  intro i t ht y
  have each (j : Fin p) : (y j)^2 ≤ 2 * (arg t y j)^2 + D := by
    have e := pow_le_pow_left₀ (abs_nonneg _) (shift_bd t ht j) 2
    rw [sq_abs] at e
    have h : (y j)^2 ≤ (scale t j * y j)^2 := by
      have sp := squares_pos t ht j
      rw [mul_pow,scale,sq_sqrt (by positivity)]
      exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right sp)
    unfold arg D
    nlinarith only [h,e,sq_nonneg (scale t j*y j - 2*shift t j)]
  have u := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at u
  have v : qsize y ≤ 2 * qsize (arg t y) + p*D := u
  unfold exponent
  linarith only [i.lower (arg t y), mul_le_mul_of_nonneg_left v lp.le]

set_option maxHeartbeats 800000 in
theorem boundary_rep (kp : 0 < κ) (Kp : 0 < K) :
    Rep (U (r:=r)) (fun i : Datum p κ K => i.B) exponent (fun i => H i.A i.B) := by
  refine ⟨pre,pre_good kp Kp,?_⟩
  intro i t ht
  let v : Params p := Sum.elim (shift t) (squares t)
  change gaussianBoundary i.A i.B v = _
  have hv (j:Fin p) : 0 < 1+v (.inr j) := by
    change 0 < 1+squares t j
    exact add_pos_of_pos_of_nonneg zero_lt_one (squares_pos t ht j)
  rw [gaussian_boundary_density i.A i.H i.inv _ i.event v hv]
  unfold testIntegral
  apply setIntegral_congr_fun i.event
  intro y _
  change ((∏ j,scale t j) * exp (exponent i t y)) / Z i = pre i t y * exp (exponent i t y)
  unfold pre; ring

set_option maxHeartbeats 800000 in
theorem uniform (r p : ℕ) (kp : 0 < κ) (Kp : 0 < K) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    spectralBounds P κ K → (∀ i j, (∑ l,A i l*A j l) = correl P i j) →
    ∀ B : Set (Vec p), MeasurableSet B →
      ContDiffOn ℝ ∞ (H (r:=r) A B) U ∧
      ∀ u ∈ U, ‖iteratedFDeriv ℝ k (H (r:=r) A B) u‖ ≤ C := by
  have h := boundary_rep (p:=p) (r:=r) kp Kp
  obtain ⟨C,cn,hC⟩ := h.bound isOpen_U exponent_good (exponent_decay Kp) k
  refine ⟨C,cn,?_⟩
  intro P A sp fac B mb
  let i := modelDatum P A kp Kp sp fac mb 0
  exact ⟨h.smooth isOpen_U exponent_good (exponent_decay Kp) i,hC i⟩

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.uniform
