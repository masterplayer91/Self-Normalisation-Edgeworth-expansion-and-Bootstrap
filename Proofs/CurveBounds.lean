import CurveMeasurable
import CurveShape

/-! Uniform Taylor bounds derived from the original covariance assumptions. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Curve
open Specification Experiments OperatorCylinder MeasureTheory Real Filter Set
open scoped BigOperators Topology Matrix
variable {p : ℕ} {κ K : ℝ}

theorem local_within (F : ℝ → ℝ) {O S : Set ℝ} (ho : IsOpen O)
    (hs : UniqueDiffOn ℝ S)
    (jet : ∀ r : ℕ, ∀ t ∈ O, HasDerivAt (iteratedDeriv r F) (iteratedDeriv (r+1) F t) t) :
    ∀ r : ℕ, ∀ t ∈ O, t ∈ S → iteratedDerivWithin r F S t = iteratedDeriv r F t := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    intro t hto hts
    rw [iteratedDerivWithin_succ]
    have eq : iteratedDerivWithin r F S =ᶠ[𝓝[S] t] iteratedDeriv r F := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hto), self_mem_nhdsWithin]
        with u hu hu'
      exact ih u hu hu'
    rw [eq.derivWithin_eq (ih t hto hts)]
    exact (jet r t hto).hasDerivWithinAt.derivWithin (hs t hts)

def coeff (F : Vec p → ℝ → ℝ) (r : ℕ) (x : Vec p) :=
  (r.factorial:ℝ)⁻¹ * iteratedDeriv r (F x) 0

theorem path_eq {n : ℕ} (np : 0 < n) (F : Vec p → ℝ → ℝ)
    (jet : ∀ r : ℕ, ∀ x, ∀ t ∈ window x,
      HasDerivAt (iteratedDeriv r (F x)) (iteratedDeriv (r+1) (F x) t) t)
    (r : ℕ) : pathCoeff F n r = coeff F r := by
  have hp : 0 < stepSize n := by unfold stepSize; positivity
  funext x
  unfold pathCoeff coeff
  rw [local_within (F x) (window_open x) (uniqueDiffOn_Icc hp) (fun l => jet l x)
    r 0 (window_zero x) (left_mem_Icc.mpr hp.le)]

set_option maxHeartbeats 800000 in
theorem uniform_path (p l : ℕ) (kp : 0 < κ) (Kp : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    spectralBounds P κ K → (∀ i j, (∑ k, A i k * A j k) = correl P i j) →
    ∀ B, MeasurableSet B →
      PathBounds (rowCurve A B) n l C ∧ ∀ r, pathCoeff (rowCurve A B) n r = coeff (rowCurve A B) r := by
  have reg := rowCurve_regular p kp Kp
  choose C cn cb using reg.bound
  let D := ∑ r ∈ Finset.range (l+2), C r
  have dn : 0 ≤ D := Finset.sum_nonneg (fun r _ => cn r)
  refine ⟨D,dn,?_⟩
  intro n hn P A sp fac B mb
  have np : 0 < n := by omega
  have hp : 0 < stepSize n := by unfold stepSize; positivity
  let d := modelDatum P A kp Kp sp fac mb
  let F := rowCurve A B
  have jet (r : ℕ) (x : Vec p) (t : ℝ) (ht : t ∈ window x) :
      HasDerivAt (iteratedDeriv r (F x)) (iteratedDeriv (r+1) (F x) t) t :=
    reg.jet r (d x) t ht
  have cap (r : ℕ) (hr : r < l+2) (x : Vec p) (t : ℝ) (ht : t ∈ window x) :
      |iteratedDeriv r (F x) t| ≤ D * size x ^ r := by
    have c : C r ≤ D := Finset.single_le_sum (f:=C) (fun i _ => cn i) (Finset.mem_range.mpr hr)
    exact (cb r (d x) t ht).trans (mul_le_mul_of_nonneg_right c (pow_nonneg (size_pos x).le r))
  have eq := path_eq np F jet
  refine ⟨⟨measurable_curve A mb _,?_,?_,?_,?_⟩,eq⟩
  · intro r
    rw [eq]
    exact measurable_const.mul (measurable_at_zero F (measurable_curve A mb) jet r)
  · intro r hr x
    rw [eq,coeff,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r.factorial:ℝ)⁻¹)]
    have h : 1 ≤ (r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos r
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ h)).trans
      (cap r (by omega) x 0 (window_zero x))
  · intro x hx
    exact smooth_of_jet (F:=F x) (uniqueDiffOn_Icc hp)
      (fun r t ht => jet r x t (window_small hn hx ht)) l
  · intro x hx t ht
    have h := window_small hn hx ht
    rw [Real.norm_eq_abs,local_within (F x) (window_open x) (uniqueDiffOn_Icc hp)
      (fun l => jet l x) _ t h ht]
    exact cap (l+1) (by omega) x t h

end SelfNormalized.FixedEndpoint.Curve
#print axioms SelfNormalized.FixedEndpoint.Curve.uniform_path
