import PhysicalCapDamping
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Topology ContDiff
namespace SelfNormalized.CutProjection

/-- A single deterministic nonnegative C∞ cutoff, with the support and local
values used in both the physical sampling law and the marked disk comparison. -/
def fixedCap (x:ℝ) := smoothTransition ((4-x^2)/3)

theorem fixedCap_range (x:ℝ) : 0≤fixedCap x ∧ |fixedCap x|≤1 := by
  have u:=smoothTransition.nonneg ((4-x^2)/3)
  exact ⟨u,(abs_of_nonneg u).trans_le (smoothTransition.le_one _)⟩

theorem fixedCap_local (x:ℝ) (hx:|x|≤1):fixedCap x=1:=by
  unfold fixedCap
  apply smoothTransition.one_of_one_le
  have s:|x|^2≤(1:ℝ)^2:=pow_le_pow_left₀ (abs_nonneg _) hx _
  rw [sq_abs] at s;linarith

theorem fixedCap_smooth : ContDiff ℝ ∞ fixedCap :=
  smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const 3)

theorem fixedCap_bounds : ∃K:ℝ,0≤K ∧ (∀y,HasDerivAt fixedCap (deriv fixedCap y) y) ∧
    (∀ y,HasDerivAt (deriv fixedCap) (deriv (deriv fixedCap) y) y) ∧ Continuous (deriv (deriv fixedCap)) ∧
    (∀y, |fixedCap y|≤K ∧ |deriv fixedCap y|≤K ∧ |deriv (deriv fixedCap) y|≤K) ∧
    (∀y,y∉Icc (-2:ℝ) 2 →fixedCap y=0 ∧ deriv fixedCap y=0 ∧ deriv (deriv fixedCap) y=0) := by
  let I:=Icc (-2:ℝ) 2
  have s1:ContDiff ℝ ∞ (deriv fixedCap):=(contDiff_infty_iff_deriv.mp fixedCap_smooth).2
  have s2:ContDiff ℝ ∞ (deriv (deriv fixedCap)):=(contDiff_infty_iff_deriv.mp s1).2
  have off (x:ℝ) (hx:x∉I):fixedCap x=0 := by
    unfold fixedCap;apply smoothTransition.zero_of_nonpos
    change ¬(-2≤x ∧ x≤2) at hx
    push_neg at hx
    by_cases x2:-2≤x
    · have z:=hx x2;nlinarith [mul_nonneg (by linarith :0≤x-2) (by linarith :0≤x+2)]
    · nlinarith [mul_nonneg (by linarith :0≤ -x-2) (by linarith :0≤ -x+2)]
  have localZero {f:ℝ→ℝ} (z:∀x,x∉I→f x=0) (x:ℝ) (hx:x∉I):deriv f x=0 := by
    have h : f=ᶠ[𝓝 x] fun _=>0 := Filter.mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds hx) (fun y hy=>z y hy)
    simpa using h.deriv_eq
  obtain ⟨K1,b1⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=I) s1.continuous.continuousOn
  obtain ⟨K2,b2⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=I) s2.continuous.continuousOn
  let K:=max 1 (max K1 K2)
  have k1:1≤K:=le_max_left ..
  have kp:0≤K:=by linarith
  have o1:=localZero off
  have o2:=localZero o1
  refine ⟨K,kp,(fun y=>(fixedCap_smooth.differentiable (by simp) y).hasDerivAt),
    (fun y=>(s1.differentiable (by simp) y).hasDerivAt),s2.continuous,?_,fun y hy=>⟨off y hy,o1 y hy,o2 y hy⟩⟩
  intro y
  refine ⟨(fixedCap_range y).2.trans k1,?_⟩
  by_cases mem:y∈I
  · exact ⟨(b1 y mem).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (b2 y mem).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · simpa [o1 y mem,o2 y mem] using kp
end SelfNormalized.CutProjection
end
end
