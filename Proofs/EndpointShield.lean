import DilationAssembly
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! An explicit extension for all mixed differences. The denominator and
its reciprocal have uniform relative derivative bounds of every order. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Shield
open Real Set Filter MeasureTheory
open scoped ContDiff Topology

def base (t : ℝ) := 1 + (t-1) * smoothTransition (4*t-1)
def denom (t : ℝ) := √(base t)
def reciprocal (t : ℝ) := (denom t)⁻¹

theorem low {t : ℝ} (h : t ≤ 1/4) : base t = 1 := by
  simp [base,smoothTransition.zero_of_nonpos (show 4*t-1 ≤ 0 by linarith)]

theorem high {t : ℝ} (h : 1/2 ≤ t) : base t = t := by
  rw [base,smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*t-1)]
  ring

theorem lower (t : ℝ) : 1/4 ≤ base t := by
  by_cases l : t ≤ 1/4
  · rw [low l]; norm_num
  by_cases h : 1/2 ≤ t
  · rw [high h]; linarith
  unfold base
  nlinarith [mul_nonneg (show 0 ≤ 1-t by linarith)
    (sub_nonneg.mpr (smoothTransition.le_one (4*t-1)))]

theorem denom_ge (t : ℝ) : 1/2 ≤ denom t := by
  have h := lower t
  exact (le_sqrt (by norm_num) (by linarith : 0 ≤ base t)).mpr (by linarith)

theorem pos (t : ℝ) : 0 < denom t := lt_of_lt_of_le (by norm_num) (denom_ge t)

theorem exact_sqrt (t : ℝ) (h : 1/2 ≤ t) : denom t = √t := by rw [denom,high h]

theorem smooth : ContDiff ℝ ∞ denom := by
  have ht : ContDiff ℝ ∞ (fun t : ℝ => smoothTransition (4*t-1)) :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have b : ContDiff ℝ ∞ base :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).mul ht)
  exact b.sqrt (fun t => ne_of_gt (by linarith [lower t]))

theorem measurable : Measurable denom := smooth.continuous.measurable

theorem reciprocal_smooth : ContDiff ℝ ∞ reciprocal := smooth.inv (fun t => (pos t).ne')

theorem power_derivatives (a : ℝ) (r : ℕ) :
    ∃ c : ℝ, ∀ t : ℝ, 0 < t →
      iteratedDeriv r (fun u : ℝ => u ^ a) t = c * t ^ (a-r) := by
  induction r with
  | zero => exact ⟨1,fun t _ => by simp⟩
  | succ r ih =>
    obtain ⟨c,eq⟩ := ih
    refine ⟨c*(a-r),?_⟩
    intro t ht
    have e : iteratedDeriv r (fun u : ℝ => u ^ a) =ᶠ[𝓝 t] fun u => c * u ^ (a-r) :=
      eventually_of_mem (Ioi_mem_nhds ht) (fun u hu => eq u hu)
    rw [iteratedDeriv_succ,e.deriv_eq,
      ((hasDerivAt_rpow_const (p:=a-r) (Or.inl ht.ne')).const_mul c).deriv,
      Nat.cast_succ,show a-((r:ℝ)+1)=a-r-1 by ring]
    ring

def Relative (f : ℝ → ℝ) : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
    |iteratedDeriv r f t| * (max 1 t)^r ≤ C * f t

theorem relative_of_power {f : ℝ → ℝ} (a : ℝ) (sm : ContDiff ℝ ∞ f)
    (fp : ∀ t, 0 < f t) (h : ∀ t : ℝ, 1 ≤ t → f t = t ^ a) : Relative f := by
  intro r
  obtain ⟨c,eq⟩ := power_derivatives a r
  have cf := sm.continuous_iteratedDeriv r (WithTop.coe_le_coe.mpr (le_top : (r:ℕ∞) ≤ ⊤))
  have cg : Continuous (fun t : ℝ => |iteratedDeriv r f t| / f t) :=
    cf.abs.div sm.continuous (fun t => (fp t).ne')
  obtain ⟨K,hK⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn cg.continuousOn
  refine ⟨max K |c|,(abs_nonneg _).trans (le_max_right ..),?_⟩
  intro t ht
  rcases le_or_gt t 1 with u|u
  · rw [max_eq_left u,one_pow,mul_one,← div_le_iff₀ (fp t)]
    have h' := hK t ⟨ht,u⟩
    rw [Real.norm_eq_abs] at h'
    exact ((le_abs_self _).trans h').trans (le_max_left ..)
  have tp : 0 < t := zero_lt_one.trans u
  have e : f =ᶠ[𝓝 t] fun z => z^a :=
    eventually_of_mem (Ioi_mem_nhds u) (fun z hz => h z (le_of_lt hz))
  rw [max_eq_right u.le,e.iteratedDeriv_eq r,eq t tp,abs_mul,
    abs_of_pos (rpow_pos_of_pos tp _),mul_assoc,← rpow_natCast,← rpow_add tp,
    sub_add_cancel,← h t u.le]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (fp t).le

theorem relative : Relative denom ∧ Relative reciprocal := by
  constructor
  · apply relative_of_power (1/2) smooth pos
    intro t h
    rw [exact_sqrt t (by linarith),sqrt_eq_rpow]
  · apply relative_of_power (-(1/2)) reciprocal_smooth (fun t => inv_pos.mpr (pos t))
    intro t h
    rw [reciprocal,exact_sqrt t (by linarith),sqrt_eq_rpow,rpow_neg (by linarith : 0 ≤ t)]

end SelfNormalized.FixedEndpoint.Shield
#print axioms SelfNormalized.FixedEndpoint.Shield.relative
