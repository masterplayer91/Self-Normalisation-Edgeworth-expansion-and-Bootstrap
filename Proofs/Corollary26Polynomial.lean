import Corollary26Audit
import PopulationPolynomials

/-! Independent check of the original Section 2 population polynomial.
The degree and cutoff parameter are fixed BEFORE n tends to infinity.
This proves the clipping and coefficient terms of the triangle inequality
under only the original moment and covariance assumptions. -/
noncomputable section
namespace SelfNormalized.Manuscript
open Specification Experiments CutProjection RowCoefficient FixedEndpoint Real Filter MeasureTheory
open scoped BigOperators Topology

theorem corollary_2_6_fixed_cutoff (s p : ℕ) (ss : 2 ≤ s) (hp : 0 < p)
    {δ M κ K : ℝ} (dp : 0 < δ) (d1 : δ ≤ 1) (m0 : 0 ≤ M) (kp : 0 < κ) (Kp : 0 < K) :
    ∀ᶠ D : ℝ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    standardRows P → momentBound P (s+1+δ) M → spectralBounds P κ K →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → ∀ B, isRectangle B →
    let τ := (D * paperX n p)⁻¹
    let m := physicalCap 1 D
    |rectangleMass P n B - rectangleMass (clippedLaw P τ) n B| +
    |testedQm P τ n m A B - expansion P A B s n| ≤
    C / (n:ℝ)^(((s:ℝ)-1+δ)/2) := by
  let q := (s:ℝ)+1+δ
  have sr : (2:ℝ) ≤ s := by exact_mod_cast ss
  have q2 : 2 < q := by dsimp [q]; linarith
  have lo : (s+1:ℕ) ≤ q := by push_cast; dsimp [q]; linarith
  have hi : q ≤ (s+2:ℕ) := by push_cast; dsimp [q]; linarith
  have lp := FixedEndpoint.ell_pos hp
  obtain ⟨U,up,hU⟩ := populationPolynomialApproximation s ss lo hi m0
    (show (0:ℝ)<1 by norm_num) kp Kp
  filter_upwards [hU, eventually_gt_atTop (0:ℝ)] with D g d0
  let V := ell p ^ (q/2)*D^q
  let W := (ell p ^ (3/2:ℝ))^s
  have vp : 0 < V := by dsimp [V]; positivity
  have wp : 0 < W := by dsimp [W]; positivity
  refine ⟨(p:ℝ)*M*V + U*(V+W), by positivity, ?_⟩
  filter_upwards [small_inputs hp q2 hi D] with n hn
  obtain ⟨np,t,w⟩ := hn
  intro P A std mom spec fac B rect τ m
  let N := (n:ℝ)^((q-2)/2)
  have nn : 0 < (n:ℝ) := by exact_mod_cast np
  have pos : 0 < N := by dsimp [N]; positivity
  have x := coupling_rate hp np (by linarith : 0 ≤ q) d0 P mom rect
  have y := g np hp t w P A B std mom spec fac rect
  have sg : √(gaussianBoundary A B 0) ≤ 1 := by
    simpa using sqrt_le_sqrt (show gaussianBoundary A B 0 ≤ 1 from measureReal_le_one)
  have b : tailScale n p q * D^q = V/N := by dsimp [V,N,tailScale]; ring
  have c : (wScale n p)^s ≤ W/N := scale_pow hp np hi
  have e : ((s:ℝ)-1+δ)/2 = (q-2)/2 := by dsimp [q]; ring
  rw [e,add_div]
  refine add_le_add x (y.trans ?_)
  rw [b]
  have h0 : 0 ≤ wScale n p := by dsimp [wScale]; positivity
  calc
    _ ≤ U * (V/N + W/N) := mul_le_mul
      (mul_le_of_le_one_right up.le sg) (add_le_add le_rfl c) (by positivity) up.le
    _ = _ := by dsimp [N]; ring

end SelfNormalized.Manuscript
#print axioms SelfNormalized.Manuscript.corollary_2_6_fixed_cutoff
#check SelfNormalized.Manuscript.corollary_2_6_fixed_cutoff
