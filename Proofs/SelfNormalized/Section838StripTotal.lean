import SelfNormalized.Section838StripLow
import SelfNormalized.Section838StripArithmetic
import SelfNormalized.Section838StripDebit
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
set_option maxHeartbeats 920000
open Set
section
variable [NeZero n] [NeZero p]

def threshold (p : ℕ) (s : ℝ) := s^2-(1+s*margin p s)

theorem residual_price (law : dataClass P M κ U) (mn : 0 ≤ M) (rp : 0 < r)
    (hs : 3 ≤ s) (ss : s ≤ L*√(logSize n p)) :
    (Base.sample P n).real (low_projection n p r s (threshold p s) s) ≤
    (1+4*(1+M)*L^4)*(logSize n p^3/n) +
        M/(r*√n/√(logSize n p))^4 * tailSum P n s := by
  have sp : 1 < s := by linarith
  have dp := zero_lt_one.trans_le (logSize_ge_one n p)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have margin₀ : margin p s ≤ s := margin_small hs
  have de : (Base.sample P n).real (small_denominator n p s) ≤
      (1+4*(1+M)*L^4)*(logSize n p^3/n) := by
    by_cases room : 4*(1+M)*L^4*(logSize n p)^3 ≤ n
    · refine ((denominator law sp).trans (union_exp mn (by linarith) ss room)).trans ?_
      apply le_mul_of_one_le_left (by positivity)
      exact le_add_of_nonneg_right (by positivity)
    · apply measureReal_le_one.trans
      rw [←mul_div_assoc]
      apply (one_le_div np).mpr
      exact (le_of_not_ge room).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (by positivity))
  exact (measureReal_mono (exception_cover sp margin₀ r)).trans
    ((measureReal_union_le _ _).trans (add_le_add de (debit law margin₀ rp)))

theorem rate_discount (mn : 0 ≤ M) (ln : 0 ≤ L) (rp : 0 < r)
    (sp : 0 ≤ s) (ss : s ≤ L*√(logSize n p)) (rs : logSize n p ^3/n ≤ 1)
    (kn : 0 ≤ K) (sc : s ≤ K*densityScale p) :
    discountCost n p M r s (threshold p s) ≤ fee M L r (2+2*K)*exp (-(s^2)/2) := by
  apply (strong_discount mn ln rp sp ss rs (1+s*margin p s)).trans
  refine mul_le_mul_of_nonneg_right ?_ (exp_nonneg _)
  unfold fee
  exact exp_le_exp.mpr (add_le_add (add_le_add (margin_bound sp kn sc) le_rfl) le_rfl)

#print axioms residual_price
#print axioms rate_discount
end

variable [NeZero k] [NeZero m] [NeZero (k+m)] [NeZero p]
variable (w : Weights ι p)

/-- High-level price of the original random endpoint strip. The upper and
lower excursions of the widths and their dependence on the data have
already been handled. The two distribution-dependent quantities remaining
are scalar leave-one-out tails and scalar block concentration profiles. -/
theorem high_level {Λ f charge : ℝ} (ep : 0 < δ) (hs : 3 ≤ s)
    (kn : 0 ≤ K) (sc : s ≤ K*densityScale p)
    (ef : c = 7*charge/f) (law : dataClass P M κ U) (mn : 0 ≤ M) (bn : 0 ≤ B) (ln : 0 ≤ L)
    (bal₁ : k+m ≤ 3*k) (bal₂ : k+m ≤ 3*m)
    (hn : 0 ≤ H) (cn : 0 ≤ c) (nn : ∀ j,0 ≤ ω j) (ws : ∑ j,ω j ≤ C)
    (rp : 0 < r) (gn : 0 ≤ g) (gb : g ≤ B*√D) (sl : 1+|s| ≤ L*√D)
    (lw : weight A ρ u ≤ L) (cb : densityScale p*c ≤ b)
    (dd : logSize (k+m) p ≤ D) (up : D ≤ Λ*logSize (k+m) p)
    (ss : |s| ≤ L₀*√(logSize (k+m) p)) (dsmall : d^2 ≤ D/(k+m:ℕ))
    (rs : logSize (k+m) p^3/(k+m:ℕ) ≤ 1) :
    let n := k+m
    let Y := rowScore P w τ d
    let Z := fun x : Rows n p => maximum .upper x + g*empirical Y x
    let u := fun x : Rows n p => 7*(charge*bill (logSize n p ^3/n) H
        (logSize n p ^3/(n:ℝ)^2) ω x)/f
    let V := fun x : Rows n p =>
      w.radius n D M τ B L d Y (halves k m x).1 +
      w.radius n D M τ B L d Y (halves k m x).2 + u x
    let μ := Base.sample P n
    let T := rateConstant M τ (L₀*r) B (L₀^2) L C H Λ b * (logSize n p ^3/n)

    let β := budget n p M τ (L₀*r) B (L₀^2) L D C H c
    let scatter := markCost (M+1) (L₀*r) (L₀^2)*(logSize n p/n)
    let R := fun j l => profile (tilt n l P s r j)
        (adjusted n (s/(2*√n)) j (scaled n g Y)) δ

    μ.real (closeBand Z V s) ≤
      ((1+4*(1+M)*L₀^4)*(logSize n p^3/n) +
        M/(r*√n/√(logSize n p))^4 * tailSum P n s +
        fee M L₀ r (2+2*K)*exp (-(s^2)/2) * ∑ j : Fin p,
          (R j m + R j k)*(5*β+2*(|s|+1/densityScale p+1)*scatter+δ)) + T := by
  intro n Y Z u' V μ T β scatter R'
  have sn : 0 ≤ s := by linarith
  have dp := zero_lt_one.trans_le (logSize_ge_one n p)
  have cap := (le_abs_self s).trans ss
  have pos : 0 ≤ L₀ := nonneg_of_mul_nonneg_left (sn.trans cap) (sqrt_pos.mpr dp)
  have qn : 0 ≤ 1/densityScale p := by unfold densityScale; positivity
  have raw := priced_band (τ:=τ) (d:=d) (s:=s) (g:=g) (ω:=ω) (ρ:=ρ) (u:=u)
    (t:=threshold p s) w sn ss ep ef law mn bn ln bal₁ bal₂ hn cn nn ws rp gn gb sl lw cb
      dd up ss dsmall rs
  apply raw.trans
  refine add_le_add (add_le_add (residual_price law mn rp hs cap)
    (mul_le_mul_of_nonneg_right (rate_discount mn pos rp sn cap rs kn sc) ?_)) le_rfl
  apply sum_nonneg
  intro j _
  have col := one_column (τ:=τ) (d:=d) (s:=s) (g:=g) (ω:=ω) (ρ:=ρ) (u:=u)
    w ss ep qn law mn bn ln bal₁ bal₂ hn cn nn ws rp.le gn gb sl lw dd dsmall rs j j
  exact measureReal_nonneg.trans col

#print axioms high_level
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
