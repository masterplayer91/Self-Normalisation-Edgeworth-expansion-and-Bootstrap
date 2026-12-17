import SelfNormalized.Section835Controls
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

open Base
variable {ν : ProbabilityMeasure ℝ} {x y : Rows n p} {I : Finset (Fin p)}
variable {f l b h e e₀ e₁ u T a : ℝ} {z : Fin p → ℝ} {N : (Fin n → ℝ) → ℝ}

def paired (ν : ProbabilityMeasure ℝ) (y : Rows n p) (I : Finset (Fin p))
    (z : Fin p → ℝ) (P : (Fin n → ℝ) → ℝ) (t v ε : ℝ) :=
  Nonempty (Cells (sample ν n) (pattern y P t I (-z)) v ε) ∧
  Nonempty (Cells (sample ν n) (pattern y P t I z) v ε)

/-- Each conditional intersection comparison has two signs. The same
column loss and the same first-draw exception serve all three trials. -/
theorem controlled_three [NeZero n] [NeZero p] (wt : boundedWeights ν B)
    (E : Set (Fin n → ℝ)) (bad : (sample ν n).real E ≤ e₀)
    (eb : e₀ ≤ e) (fp : 0 < f) (hn : 0 ≤ h)
    (fit : ∀ y, (y=x ∨ ∃ w ∉ E, y=draw x w) → Controlled ν x y I l b (logSize n p) B C)
    (shift : ∀ w ∉ E, |N w| ≤ h/2)
    (room : 3*h ≤ 2*f*(s-l))
    (ap : 0 < a) (ta : |s|+h/f ≤ a)
    (near : ∀ j ∈ I, C*colRisk (logSize n p) x j < logSize n p^2)
    (width : ∀ j ∈ I, a^2*(C*colRisk (logSize n p) x j) +
      logSize n p^2*(h/2/f)^2 < logSize n p^2*(a*z j))
    (budget : e₀+4*(logSize n p^3/n)+b ≤ e₁)
    (lower : ∀ d : ℝ, |d| ≤ h →
      paired ν x I z (fun _ => 0) (s+d/f) (u+d) (e-e₁))
    (upper : ∀ w ∉ E, ∀ d : ℝ, |d| ≤ h →
      paired ν (draw x w) I z (fun _ => 0) (s+d/f) (u+d+N w) (e-e₁))
    (displaced : ∀ d : ℝ, |d| ≤ h →
      paired ν x I z (fun w => N w/f) (s+d/f) (u+d+T) (e-e₁)) :
    ThreeTrials ν x N s f u T e h := by
  have dp := zero_lt_one.trans_le (logSize_ge_one n p)
  have one (y : Rows n p) (hy : y=x ∨ ∃ w ∉ E, y=draw x w)
      (d : ℝ) (hd : |d| ≤ h) (P : (Fin n → ℝ) → ℝ) (v : ℝ)
      (ps : ∀ w ∉ E, |P w| ≤ h/2/f)
      (q : paired ν y I z P (s+d/f) v (e-e₁)) :
      Nonempty (Trial ν y P (s+d/f) v e) := by
    have rule := fit y hy
    have atd : |s+d/f| ≤ a := by
      refine (abs_add_le ..).trans (le_trans (add_le_add le_rfl ?_) ta)
      rw [abs_div,abs_of_pos fp]
      exact div_le_div_of_nonneg_right hd fp.le
    have safe (w) (hw : w ∉ E) : l+P w ≤ s+d/f ∧ |P w| ≤ h/2/f := by
      refine ⟨?_,ps w hw⟩
      have p1 := (le_div_iff₀ fp).mp ((abs_le.mp (ps w hw)).2)
      apply (sub_le_iff_le_add').mp
      rw [le_div_iff₀ fp]
      linarith only [p1,room,(abs_le.mp hd).1]
    refine ⟨retained_trial wt dp rule.fit.fits rule.dc ap atd E bad safe
      (fun j hj => (rule.sc j).trans_lt (near j hj)) ?_ ?_ q.1.some q.2.some⟩
    · exact fun j hj => (add_le_add (mul_le_mul_of_nonneg_left (rule.sc j)
        (sq_nonneg a)) le_rfl).trans_lt (width j hj)
    exact (add_le_add (add_le_add le_rfl exp_squares) le_rfl).trans budget
  have zero : ∀ _w ∉ E, |(0:ℝ)| ≤ h/2/f := by
    intro _ _; rw [abs_zero]; positivity
  refine ⟨fun d hd => one x (Or.inl rfl) d hd _ _ zero (lower d hd),
    ⟨E,bad.trans eb,fun w hw => ⟨shift w hw, fun d hd =>
      one _ (Or.inr ⟨w,hw,rfl⟩) d hd _ _ zero (upper w hw d hd)⟩⟩,?_⟩
  intro d hd
  refine one x (Or.inl rfl) d hd _ _ ?_ (displaced d hd)
  intro w hw
  rw [abs_div,abs_of_pos fp]
  exact div_le_div_of_nonneg_right (shift w hw) fp.le

#print axioms controlled_three
end OrdinaryWildThreeHalves.Calibration.Endpoints
