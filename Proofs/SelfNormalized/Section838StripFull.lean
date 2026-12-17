import SelfNormalized.Section838StripNarrow
import SelfNormalized.Section838StripCross
import SelfNormalized.Section838StripScatter
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 950000
open Set
variable [NeZero k] [NeZero m] [NeZero (k+m)] [NeZero p]
variable (w : Weights ι p)

/-- Price a crossing at a given coordinate using any of the crossing tilts.
Setting z to zero gives the original (untilted) sampling law. -/
theorem one_column {z h : ℝ} (hz : |z| ≤ L₀*√(logSize (k+m) p))
    (ep : 0 < δ) (hp : 0 ≤ h)
    (law : dataClass P M κ U) (mn : 0 ≤ M) (bn : 0 ≤ B) (ln : 0 ≤ L)
    (bal₁ : k+m ≤ 3*k) (bal₂ : k+m ≤ 3*m)
    (hn : 0 ≤ H) (cn : 0 ≤ c) (nn : ∀ j,0 ≤ ω j) (ws : ∑ j,ω j ≤ C)
    (rn : 0 ≤ r) (gn : 0 ≤ g) (gb : g ≤ B*√D) (sl : 1+|s| ≤ L*√D)
    (lw : weight A ρ u ≤ L)
    (dd : logSize (k+m) p ≤ D)
    (dsmall : d^2 ≤ D/(k+m:ℕ))
    (rs : logSize (k+m) p^3/(k+m:ℕ) ≤ 1) :
    let n := k+m
    let Y := rowScore P w τ d
    let W := fun x : Rows n p => half w n D M τ B L d Y H c ω (halves k m x).1 +
                     half w n D M τ B L d Y H c ω (halves k m x).2

    let b := budget n p M τ (L₀*r) B (L₀^2) L D C H c
    let scatter := markCost (M+1) (L₀*r) (L₀^2)*(logSize n p/n)
    ∀ j ℓ : Fin p,
      let R := fun l => profile (tilt n l P z r ℓ)
        (adjusted n (s/(2*√n)) j (scaled n g Y)) δ
      (tilt n n P z r ℓ).real
        {x | |component x j + shift n (scaled n g Y) x - s| ≤ W x ∧ W x ≤ h} ≤
      (R m+R k)*(5*b+2*(|s|+h+1)*scatter+δ) := by
  intro n Y W b₀ scatter j ℓ R'
  have ym := (actual_score law mn w τ d).meas
  have wm := half_meas (m:=k) (n:=n) (D:=D) (M:=M) (τ:=τ) (B:=B)
    (L:=L) (d:=d) (H:=H) (c:=c) (ω:=ω) w ym
  have zm := half_meas (m:=m) (n:=n) (D:=D) (M:=M) (τ:=τ) (B:=B)
    (L:=L) (d:=d) (H:=H) (c:=c) (ω:=ω) w ym
  have le₁ : k ≤ k+m := by omega
  have le₂ : m ≤ k+m := by omega
  have wn := (half_guard w le₁ mn bn ln gn gb sl dd lw hn cn nn Y τ d).2
  have zn := (half_guard w le₂ mn bn ln gn gb sl dd lw hn cn nn Y τ d).2
  obtain ⟨_,wt⟩ := prices (s:=z) (r:=r) (L₀:=L₀) (d:=d) (τ:=τ) (C:=C) (D:=D) (H:=H) (ω:=ω) w law mn bn ln le₁ bal₁ dd dsmall rs hn cn nn ws rn hz
  obtain ⟨_,zt⟩ := prices (s:=z) (r:=r) (L₀:=L₀) (d:=d) (τ:=τ) (C:=C) (D:=D) (H:=H) (ω:=ω) w law mn bn ln le₂ bal₂ dd dsmall rs hn cn nn ws rn hz

  obtain ⟨wi',wb⟩ := wt ℓ
  obtain ⟨zi',zb⟩ := zt ℓ
  obtain ⟨q₁i,q₁b⟩ := square_price law mn le₁ bal₁ hz rn j ℓ
  obtain ⟨q₂i,q₂b⟩ := square_price law mn le₂ bal₂ hz rn j ℓ
  let v := fun x : Vec p => (z/√n)*cut (r*√n/√(logSize n p)) (x ℓ)
  have vm : Measurable v := measurable_const.mul ((cut_measurable _).comp (measurable_pi_apply _))
  have cap := (cut_cap hz dd rn ℓ).2
  let Q := rowTilt P v vm cap
  have eq (i : ℕ) : tilt n i P z r ℓ = Base.sample Q i := Base.sample_tilt_eq P v vm cap i
  rw [eq k] at wi' wb q₁i q₁b
  rw [eq m] at zi' zb q₂i q₂b
  unfold R'
  rw [eq n,eq m,eq k]
  have fm : Measurable (scaled n g Y) := measurable_const.mul ym
  have v1 (x : Rows k p) := (le_mul_of_one_le_left
    (sq_nonneg (shift n (scaled n g Y) x)) (le_add_of_nonneg_right (abs_nonneg s))).trans (wn x).1
  have v2 (x : Rows m p) := (le_mul_of_one_le_left
    (sq_nonneg (shift n (scaled n g Y) x)) (le_add_of_nonneg_right (abs_nonneg s))).trans (zn x).1
  exact crossing (k:=k) (m:=m) (b:=b₀) (C:=scatter) (δ:=δ) (d:=h) Q s j fm ep hp _ _
      wm zm v1 v2 wi' zi' wb zb q₁i q₂i q₁b q₂b

#print axioms one_column
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
