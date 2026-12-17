import SelfNormalized.Section818ShellBase
open Real MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Scatter
set_option maxHeartbeats 1400000

/-- A one-column bound with the exact sliding nonlinear cutoff. The
width of a shell scales with the square of the quadratic deviation.
Only two tilted measures occur, independent of the shell index. -/
theorem nonlinear_shell {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {t σ r A C : ℝ} (xm : Measurable X) (ym : Measurable Y)
    (tn : 0 ≤ t) (sp : 0 < σ) (rh : t^2 + 1/σ ≤ r)
    (tilt : ∀ s : ℝ, s = r ∨ s = -r →
      let h := fun w => t*X w + s*Y w
      Integrable (fun w => exp (h w)) μ ∧
      (∫ w, exp (h w) ∂μ) ≤ exp (t^2/2+C) ∧
      ∀ b : ℝ, 0 < b →
        (μ.tilted h).real {w | |X w-t/2*Y w-t| ≤ b} ≤ A*(b+σ^2)) :
    μ.real {w | t*√(1+Y w) ≤ X w ∧ X w-t/2*Y w ≤ t ∧ 0 ≤ 1+Y w} ≤
      shellK * exp (-t^2/2+C)*A*(1+t)*σ^2 := by
  let E := {w | t*√(1+Y w) ≤ X w ∧ X w-t/2*Y w ≤ t ∧ 0 ≤ 1+Y w}
  let H := fun s w => t*X w+s*Y w
  let d := fun k : ℕ => (1+t)*(1+(k:ℝ)^2)*σ^2
  let strip := fun k => {w | |X w-t/2*Y w-t| ≤ d k}
  let part := fun (s : ℝ) (k : ℕ) => {w | t^2+(k:ℝ) ≤ H s w} ∩ strip k
  let D := exp (-t^2/2+C)*A*(1+t)*σ^2
  have an : 0 ≤ A := nonneg_of_mul_nonneg_left (measureReal_nonneg.trans
    ((tilt r (Or.inl rfl)).2.2 1 zero_lt_one)) (by positivity)
  have dn : 0 ≤ D := by unfold D; positivity
  have pm (s : ℝ) (k : ℕ) : MeasurableSet (part s k) :=
    (measurableSet_le measurable_const ((xm.const_mul t).add (ym.const_mul s))).inter
      (measurableSet_le ((xm.sub (ym.const_mul (t/2))).sub_const t).abs measurable_const)
  have fee (s : ℝ) (hs : s = r ∨ s = -r) (k : ℕ) :
      μ.real (part s k) ≤ 2*D*shellBill k := by
    obtain ⟨hi,he,hb⟩ := tilt s hs
    haveI : IsProbabilityMeasure (μ.tilted (H s)) := isProbabilityMeasure_tilted hi
    have lhs := shell_tilt μ (H s) (t^2+k) (part s k) (pm s k) hi (fun _ hw=>hw.1)
    have prob : (μ.tilted (H s)).real (part s k) ≤ A*(d k+σ^2) :=
      (measureReal_mono (s₂:=strip k) inter_subset_right).trans (hb _ (by unfold d;positivity))
    have dl : σ^2 ≤ d k := le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right tn) (le_add_of_nonneg_right (sq_nonneg _)))
    have dm : A*(d k+σ^2) ≤ A*(2*d k) := mul_le_mul_of_nonneg_left (by linarith) an
    refine lhs.trans ((mul_le_mul (mul_le_mul_of_nonneg_right he (exp_nonneg _)) (prob.trans dm)
      measureReal_nonneg (by positivity)).trans_eq ?_)
    rw [←exp_add, show t^2/2+C+-(t^2+k) = (-t^2/2+C)+(-(k:ℝ)) by ring,exp_add]
    unfold D d shellBill
    ring
  let parts := fun k => part r k ∪ part (-r) k
  have total (k : ℕ) : μ.real (parts k) ≤ 4*D*shellBill k :=
    (measureReal_union_le ..).trans ((add_le_add (fee r (Or.inl rfl) k)
      (fee (-r) (Or.inr rfl) k)).trans_eq (by ring))
  have cover : E ⊆ ⋃ k, parts k := by
    intro w hw
    let k := ⌊|Y w|/σ⌋₊
    obtain ⟨q,l⟩ := shell_gap tn sp rh hw.1 hw.2.1 hw.2.2 k
      (Nat.floor_le (by positivity)) (Nat.lt_floor_add_one _)
    apply mem_iUnion.mpr
    refine ⟨k,?_⟩
    rcases le_total 0 (Y w) with y|y
    · rw [abs_of_nonneg y] at q
      exact Or.inl ⟨q,l⟩
    · rw [abs_of_nonpos y,mul_neg,←neg_mul r (Y w)] at q
      exact Or.inr ⟨q,l⟩
  exact (shell_sum μ E parts dn total cover).trans_eq (by unfold D;ring)

end OrdinaryWildThreeHalves.EvenFit.Scatter
