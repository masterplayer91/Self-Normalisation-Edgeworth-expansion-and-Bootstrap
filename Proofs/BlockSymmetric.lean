import BlockMasks
/-! A symmetric, mixed finite difference on precisely r original rows.
The law is fixed as n varies, and clipping occurs inside the integrand. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Block
open Specification Experiments OperatorCylinder Dilation MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ q : ℝ}

open ProbabilityTheory RowCoefficient

theorem prefix_full {j : ℕ} (hj : j < n) (P : RowLaw p)
    (A : Matrix (Fin p) (Fin p) ℝ) {B : Set (Vec p)} (mb : MeasurableSet B) :
    actual P A B n j =
      ∫ x, full A B n j x ∂rawSample (clippedLaw P (√(n:ℝ))) j := by
  let S := Iio (⟨j,hj⟩ : Fin n)
  have sc : S.card = j := Fin.card_Iio _
  have sm (f : Fin n → ℝ) : (∑ i : S, f i) = ∑ i : Fin n, if i.val < j then f i else 0 := by
    rw [← sum_subtype S (fun i => Iff.rfl) f,← sum_filter]
    have he : S = univ.filter (fun i : Fin n => i.val < j) := by
      ext i
      simp only [S,mem_Iio,mem_filter,mem_univ,true_and]
      rfl
    rw [he]
  have he (x : Rows n p) : selected A B n S x = gaussianBoundary A B (shifts j x) := by
    unfold selected full
    apply congrArg (gaussianBoundary A B)
    funext l
    cases l with
    | inl l => simp only [Sum.elim_inl,sc,sm (fun i => x i l),shifts]
    | inr l => simp only [Sum.elim_inr,sc,sm (fun i => (x i l)^2),shifts]
  have eq := selected_eval (clippedLaw P (√(n:ℝ))) A mb n S
  simp_rw [he] at eq
  rw [sc] at eq
  rw [prefix_identity hj]
  exact eq

def clip (n : ℕ) (x : Rows r p) : Rows r p := fun i => cutVec (√(n:ℝ)) (x i)

theorem clip_law (P : RowLaw p) (n r : ℕ) :
    MeasurePreserving (clip n) (rawSample P r) (rawSample (clippedLaw P (√(n:ℝ))) r) := by
  have cm : Measurable (cutVec (p:=p) (√(n:ℝ))) := by
    apply measurable_pi_lambda; intro k
    exact (measurable_id.piecewise (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const).comp (measurable_pi_apply k)
  apply measurePreserving_pi
  intro k
  exact ⟨cm,rfl⟩

def term (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p)) (n : ℕ)
    (S : Finset (Fin r)) (x : Rows r p) :=
  (-1:ℝ)^(r-S.card) * selected A B n S (clip n x)

def alternating (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p)) (n : ℕ) (x : Rows r p) :=
  (n.choose r : ℝ) * ∑ S ∈ (univ : Finset (Fin r)).powerset, term A B n S x

theorem term_integrable (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    {B : Set (Vec p)} (mb : MeasurableSet B) (n : ℕ) (S : Finset (Fin r)) :
    Integrable (term A B n S) (rawSample P r) := by
  have m := (selected_meas A mb n S).comp (clip_law P n r).measurable
  apply Integrable.const_mul
  apply (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  change ‖selected A B n S (clip n x)‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ selected A B n S (clip n x) from ENNReal.toReal_nonneg)]
  exact measureReal_le_one

theorem alternating_integrable (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    {B : Set (Vec p)} (mb : MeasurableSet B) (n r : ℕ) :
    Integrable (alternating A B n) (rawSample P r) :=
  (integrable_finset_sum _ (fun S _ => term_integrable P A mb n S)).const_mul _

theorem alternating_eval (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    {B : Set (Vec p)} (mb : MeasurableSet B) (hr : r < n) :
    (∫ x, alternating A B n x ∂rawSample P r) =
      (n.choose r:ℝ) * fd (actual P A B n) r 0 := by
  have single (S : Finset (Fin r)) :
      (∫ x, selected A B n S (clip n x) ∂rawSample P r) = actual P A B n S.card := by
    have le : S.card ≤ r := by simpa using card_le_univ S
    rw [prefix_full (le.trans_lt hr) P A mb,← selected_eval (clippedLaw P (√(n:ℝ))) A mb n S,
      ← (clip_law P n r).map_eq,integral_map (clip_law P n r).measurable.aemeasurable
        (selected_meas A mb n S).aestronglyMeasurable]
  have id := mask_sum (univ : Finset (Fin r)) (actual P A B n)
  rw [card_univ,Fintype.card_fin] at id
  unfold alternating
  rw [integral_const_mul,integral_finset_sum _ (fun S _ => term_integrable P A mb n S),← id]
  congr 1
  apply sum_congr rfl
  intro S _
  unfold term
  rw [integral_const_mul,single]

end SelfNormalized.FixedEndpoint.Block
#print axioms SelfNormalized.FixedEndpoint.Block.alternating_eval
