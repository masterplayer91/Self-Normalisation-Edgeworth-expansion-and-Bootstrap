import DilationLimit
import DilationNewton
/-! An anonymous expansion of the short differences suffices. No coefficients
from the cumulant construction occur in the remaining short-sample input. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Dilation
open Specification Experiments MeasureTheory Real Filter Finset
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ : ℝ}

/-- Only orders two through s−1. The same approximant must work across sample
sizes for each fixed law, covariance factor and rectangle. -/
def ShortEstimate (p s : ℕ) (δ M κ K : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    standardRows P → momentBound P (s+1+δ) M → spectralBounds P κ K →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → ∀ B, isRectangle B →
    ∃ F : ℕ → ℝ, Poly s F ∧ ∀ n : ℕ, N ≤ n →
      |tail P A B s n - F n| ≤ C / (n:ℝ)^(((s:ℝ)-1+δ)/2)

theorem short_two (p : ℕ) (δ M κ K : ℝ) : ShortEstimate p 2 δ M κ K := by
  refine ⟨0,le_rfl,0,?_⟩
  intro P A _ _ _ _ B _
  exact ⟨fun _ => 0,poly_const (by decide) _,by simp [tail]⟩

theorem upgrade (ss : 1 ≤ s) (dp : 0 < δ) {C D w : ℝ} (cn : 0 ≤ C) (dn : 0 ≤ D)
    (wn : 0 ≤ w) {f g F : ℕ → ℝ} (pg : Poly s g) (pf : Poly s F)
    (old : ∀ n : ℕ, 0 < n →
      |f n - g n| ≤ D / (n:ℝ)^(((s:ℝ)-1+δ)/2) * (1+(((s:ℝ)-1+δ)/2)*log n)^w)
    {N : ℕ} (new : ∀ n : ℕ, N ≤ n → |f n - F n| ≤ C / (n:ℝ)^(((s:ℝ)-1+δ)/2)) :
    ∀ n : ℕ, N ≤ n → 0 < n → |f n - g n| ≤ C / (n:ℝ)^(((s:ℝ)-1+δ)/2) := by
  have eq : ∀ n : ℕ, 0 < n → F n = g n := by
    apply identify pf pg
    intro n hn
    have a := limit_from_log ss dp dn wn (fun k => f k - g k)
      ((eventually_gt_atTop 0).mono old) hn
    have b := limit_from_rate ss dp cn (fun k => f k - F k)
      ((eventually_ge_atTop N).mono new) hn
    have e : stretch s (fun k => F k - g k) n =
        fun j => stretch s (fun k => f k - g k) n j - stretch s (fun k => f k - F k) n j := by
      funext j
      dsimp [stretch]
      ring
    rw [e]
    simpa only [sub_zero] using a.sub b
  intro n h hn
  rw [← eq n hn]
  exact new n h

theorem first_weighted (p s : ℕ) (dp : 0 < δ) (d1 : δ ≤ 1) (m0 : 0 ≤ M)
    (kp : 0 < κ) (Kp : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    momentBound P (s+1+δ) M → spectralBounds P κ K →
    (∀ i j, (∑ k, A i k * A j k) = correl P i j) → ∀ B, isRectangle B →
    |(n:ℝ) * fd (actual P A B n) 1 0 - one P A B s n| ≤ C / (n:ℝ)^(((s:ℝ)-1+δ)/2) := by
  obtain ⟨C,cn,core⟩ := Curve.first_difference p s dp d1 m0 kp Kp
  refine ⟨C,cn,?_⟩
  intro n hn P A mom sp fac B rect
  have mb : MeasurableSet B := by
    obtain ⟨I,h,rfl⟩ := rect
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => (measurable_pi_apply _) (h j).measurableSet
  rw [one,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  exact core n hn P A mom sp fac B mb

theorem combine (ss : 2 ≤ s) (dp : 0 < δ) (d1 : δ ≤ 1) {N : ℕ} (big : 4 ≤ N)
    {C D U V : ℝ} (cn : 0 ≤ C) (dn : 0 ≤ D) (un : 0 ≤ U) (vn : 0 ≤ V) (m0 : 0 ≤ M)
    (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p))
    (mom : momentBound P (s+1+δ) M) (rect : isRectangle B)
    (old : ∀ n : ℕ, 0 < n → |rectangleMass P n B - expansion P A B s n| ≤
      D / (n:ℝ)^(((s:ℝ)-1+δ)/2) * (1+(((s:ℝ)-1+δ)/2)*log n)^((s:ℝ)+1+δ+1))
    (first : ∀ n : ℕ, N ≤ n → |(n:ℝ) * fd (actual P A B n) 1 0 - one P A B s n| ≤
      U / (n:ℝ)^(((s:ℝ)-1+δ)/2))
    (mixed : ∀ n : ℕ, N ≤ n → MixedRows P A B s n V)
    {F : ℕ → ℝ} (pf : Poly s F)
    (later : ∀ n : ℕ, N ≤ n → |tail P A B s n - F n| ≤ C / (n:ℝ)^(((s:ℝ)-1+δ)/2)) :
    ∀ n : ℕ, N ≤ n → 0 < n →
      |rectangleMass P n B - expansion P A B s n| ≤
      ((p:ℝ)*M + ((s:ℝ)+1)*V + U + C) / (n:ℝ)^(((s:ℝ)-1+δ)/2) := by
  have pos : 0 < s := by omega
  refine upgrade pos dp (by positivity) dn (by positivity : 0 ≤ (s:ℝ)+1+δ+1)
    (f:=fun n => rectangleMass P n B) (poly_expansion pos P A B)
    (((poly_const pos (gaussianBoundary A B 0)).add (poly_one ss P A B)).add pf) old ?_
  intro n hn
  have np : 0 < n := by omega
  have qm : (s:ℝ)+1+δ ≤ (s+2:ℕ) := by push_cast; linarith
  have am := clipped_newton np (by positivity) qm vn P A mom rect (mixed n hn)
  rw [newton_split ss np,show ((s:ℝ)+1+δ-2)/2=((s:ℝ)-1+δ)/2 by ring] at am
  have m := add_le_add (add_le_add am (first n hn)) (later n hn)
  let a := rectangleMass P n B
  let b := gaussianBoundary A B 0
  let u := (n:ℝ) * fd (actual P A B n) 1 0
  let v := tail P A B s n
  let w := one P A B s n
  change |a - (b + w + F n)| ≤ _
  rw [show a - (b + w + F n) = (a - (b + u + v) + (u-w)) + (v-F n) by ring]
  exact (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans
    (m.trans_eq (by ring)))

end SelfNormalized.FixedEndpoint.Dilation
#print axioms SelfNormalized.FixedEndpoint.Dilation.combine
