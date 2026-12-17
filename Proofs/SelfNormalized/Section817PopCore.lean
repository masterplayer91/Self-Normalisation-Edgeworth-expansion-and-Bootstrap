import SelfNormalized.Section816Coverage
import PositiveMargin

/-! The fourth-moment logarithm in the deterministic approximation can be
removed under any fixed positive moment margin. In particular this applies
to the original sixth-moment class for the one-sided calibration. -/
open Real MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge
open DoubleWild
open SelfNormalized.WildCube (Data)
open SelfNormalized SelfNormalized.Specification SelfNormalized.Experiments
set_option maxHeartbeats 1800000

theorem logfree_rect {U κ K b ρ ε:ℝ} (ep:0<ε) (m0:0≤U)
    (kp:0<κ) (Kp:0<K) (bp:0<b) (r0:0≤ρ) (r1:ρ<1) :
    ∃ C S : ℝ, 0<C ∧ 0<S ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p]
      (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ),
      standardRows P → momentBound P (4+ε) U → spectralBounds P κ K →
      (∀i j,(∑z,A i z*A j z)=correl P i j) →
      projectedGap P ⌈S*(1+log n)⌉₊ b ρ → ∀ B,isRectangle B →
      |rectangleMass P n B - expansion P A B 2 n| ≤ C * ((ell p)^3/n) := by
  obtain ⟨C,S,cp,sp,h⟩ := Manuscript.higher_order_margin 2 (by decide) (δ:=1)
    (by norm_num) le_rfl ep m0 kp Kp bp r0 r1
  rw [show ((2:ℕ):ℝ)+1+1=4 by norm_num] at h
  refine ⟨2*C,S,by positivity,sp,?_⟩
  intro n p _ _ P A st mom spec fac gap B rect
  have hn := NeZero.pos n
  have hp := NeZero.pos p
  have t := h n p hn hp P A st mom spec fac gap B rect
  rw [AuditRevision.cubic_dimension_scale hn hp,RowCoefficient.fourthTail hp] at t
  have he : 1 ≤ ell p := le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hp))
  have h23 : (ell p)^2/n ≤ (ell p)^3/n :=
    div_le_div_of_nonneg_right (pow_le_pow_right₀ he (by decide)) (by positivity)
  apply t.trans
  calc
    _ ≤ C * ((ell p)^3/n + (ell p)^3/n) := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl h23) cp.le
    _ = _ := by ring

theorem deterministic_upper_six {M U κ K b ρ:ℝ}
    (kp:0<κ) (Kp:0<K) (bp:0<b) (r0:0≤ρ) (r1:ρ<1) :
    ∃ C S : ℝ, 0<C ∧ 0<S ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p]
      (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ),
      dataClass6 P M κ K U → ProjCramer P S b ρ n →
      (∀i j,(∑z,A i z*A j z)=correl P i j) →
      ∀ t : ℝ, |rectangleMass P n (upper p t) - gaussianMaxCDF A t - correction P n A t| ≤
        C * ((ell p)^3/n) := by
  obtain ⟨C,S,cp,sp,h⟩ := logfree_rect (by norm_num : (0:ℝ)<2)
    (le_max_left 0 U) kp Kp bp r0 r1
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ P A data cr fac t
  have d := as_data data.1 cr bp
  have m : momentBound P (4+2) (max 0 U) := by
    intro j
    simpa only [show (4+2:ℝ)=(6:ℕ) by norm_num, Real.rpow_natCast, Even.pow_abs (by decide : Even 6)]
      using And.intro (data.2 j).1 ((data.2 j).2.trans (le_max_right 0 U))
  have t0 := h n p P A d.std m d.spectrum fac d.gap (upper p t) (rectangle p t)
  rw [expansion_two_terms,g_eq,← sub_sub] at t0
  exact t0

end OrdinaryWildThreeHalves.Section811.Bridge
