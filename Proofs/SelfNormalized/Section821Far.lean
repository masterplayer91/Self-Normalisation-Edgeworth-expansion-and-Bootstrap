import SelfNormalized.Section821Observed
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

theorem incl {s d z w:ℝ} (sp:0<s) (sq:s*z^2≤2*w) (h:|d+z-s|≤w)
    (cap:w≤1/(8*s)): |d-s|≤1/s:=by
  have zz:|z|≤1/(2*s):=by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,sq_abs]
    have ww:=(le_div_iff₀ (by positivity)).mp cap
    nlinarith only [mul_le_mul_of_nonneg_left sq sp.le,ww]
  have h₀:|d-s|≤ w+1/(2*s):=by
    rw [show d-s=d+z-s-z by ring]
    exact (abs_sub ..).trans (add_le_add h zz)
  refine h₀.trans ((add_le_add_right cap (1/(2*s))).trans ?_)
  rw [show 1/(8*s)+1/(2*s)=(5/8)*(1/s) by ring]
  exact mul_le_of_le_one_left (by positivity) (by norm_num)

theorem guard_square {s γ:ℝ} {w₁:Rows k p→ℝ} {w₂:Rows m p→ℝ}
    (g1:Guard (k+m) A γ u s f w₁) (g2:Guard (k+m) A γ u s f w₂)
    (sp:0<s) (x:Rows (k+m) p):
    s*(shift (k+m) f x)^2≤2*(w₁ (halves k m x).1+w₂ (halves k m x).2):=by
  let y:=(halves k m x).1
  let z:=(halves k m x).2
  have eq:shift (k+m) f x=shift (k+m) f y+shift (k+m) f z:=by
    conv => lhs;rw [←recover_halves (k:=k) (m:=m) x]
    change shift _ _ (Fin.append y z)=_
    simp only [shift,Fin.sum_univ_add,Fin.append_left,Fin.append_right];ring
  rw [eq]
  have a:=(g1 y).1
  have b:=(g2 z).1
  rw [abs_of_pos sp] at a b
  change _≤2*(w₁ y+w₂ z)
  nlinarith only [a,b,sq_nonneg (shift (k+m) f y),sq_nonneg (shift (k+m) f z),
    mul_nonneg sp.le (sq_nonneg (shift (k+m) f y-shift (k+m) f z))]

theorem restrict_event {Ω:Type} [MeasurableSpace Ω] {s:ℝ} (sp:0<s)
    (y:Ω→ℝ) {E:Set Ω} (em:MeasurableSet E) (sub:∀x∈E,|y x-s|≤1/s):
    ∃W:Ω→ℝ, Measurable W ∧ {x| |y x-s|≤W x ∧ W x≤1/s}=E:=by
  classical
  refine ⟨E.piecewise (fun _=>1/s) (fun _=>1/s+1),measurable_const.piecewise em measurable_const,?_⟩
  ext x
  by_cases e:x∈E
  · simpa [e] using sub x e
  · simp [e]

end OrdinaryWildThreeHalves.EvenFit.Moving
