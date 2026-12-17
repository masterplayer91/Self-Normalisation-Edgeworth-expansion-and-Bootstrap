import RowExperiment
open MeasureTheory Set Function Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.BootstrapInterpolation
variable {E : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E]
variable (P G : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure G]

theorem step_commutes_defect (Q : Measure E) [IsProbabilityMeasure Q] :
    Function.Commute (step Q) (defect P G) := by
  intro f
  change step Q (difference (step P f) (step G f)) = difference (step P (step Q f)) (step G (step Q f))
  rw [step_difference,step_comm Q P,step_comm Q G]

theorem mixed_commutes_defect (n m k : ℕ) (f : Test E) :
    mixed P G n m ((defect P G)^[k] f) = (defect P G)^[k] (mixed P G n m f) := by
  unfold mixed
  rw [((step_commutes_defect P G G).iterate_iterate (n-m) k) f,
    ((step_commutes_defect P G P).iterate_iterate m k) _]

private theorem step_close (Q : Measure E) [IsProbabilityMeasure Q] (f g : Test E)
    {e : ℝ} (cl : ∀ y, |f.value y - g.value y| ≤ e) (x : E) :
    |(step Q f).value x - (step Q g).value x| ≤ e := by
  change |(∫y,f.value (x+y) ∂Q)-(∫y,g.value (x+y) ∂Q)| ≤ _
  have intf : Integrable (fun y => f.value (x+y)) Q := f.integrable_comp _ (measurable_const.add measurable_id)
  have intg : Integrable (fun y => g.value (x+y)) Q := g.integrable_comp _ (measurable_const.add measurable_id)
  rw [← integral_sub intf intg]
  simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using
    norm_integral_le_of_norm_le_const (μ:=Q) (f:=fun y=>f.value (x+y)-g.value (x+y))
      (C:=e) (ae_of_all _ fun y=> by simpa only [Real.norm_eq_abs] using cl (x+y))

theorem iterated_defect_close (f g : Test E) {e : ℝ}
    (cl : ∀ x, |f.value x - g.value x| ≤ e) (k : ℕ) (x : E) :
    |((defect P G)^[k] f).value x - ((defect P G)^[k] g).value x| ≤ 2^k*e := by
  induction k generalizing x with
  | zero => simpa using cl x
  | succ j ih =>
    let F := (defect P G)^[j] f
    let H := (defect P G)^[j] g
    have pp := step_close P F H ih x
    have gg := step_close G F H ih x
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change |((step P F).value x - (step G F).value x) -
      ((step P H).value x - (step G H).value x)| ≤ _
    rw [pow_succ]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp pp).1,(abs_le.mp gg).2],
      by linarith only [(abs_le.mp pp).2,(abs_le.mp gg).1]⟩

/-- Mixed-law smoothing can be performed before any of the four signed row
differences. Every approximating score may depend on the number of retained
original rows. A sup-norm smoothing error is charged at most 2^k times. -/
theorem replacement_from_continuations (A : Set E) (ha : MeasurableSet A) (n k : ℕ)
    (kn : k ≤ n) (x : E) (e d : ℝ) (e0 : 0 ≤ e) (d0 : 0 ≤ d)
    (cont : ∀ m, m+k ≤ n → ∃ S : Test E,
       (∀ y, |(mixed P G (n-k) m (indicatorTest A ha)).value y - S.value y| ≤ e) ∧
       |((defect P G)^[k] S).value x| ≤ d) :
    |(Measure.pi (fun _ : Fin n=>P)).real {y | x+∑i,y i∈A} -
      ∑j ∈ range k,(n.choose j:ℝ)*((step G)^[n-j] ((defect P G)^[j] (indicatorTest A ha))).value x|
       ≤ (n.choose k:ℝ)*(2^k*e+d) := by
  apply iid_event_expansion P G A ha n k kn x (by positivity)
  intro m hm
  obtain ⟨S,s1,s2⟩ := cont m hm
  rw [mixed_commutes_defect]
  have h := iterated_defect_close P G _ S s1 k x
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1,(abs_le.mp s2).1],
    by linarith only [(abs_le.mp h).2,(abs_le.mp s2).2]⟩

end SelfNormalized.BootstrapInterpolation
#print axioms SelfNormalized.BootstrapInterpolation.replacement_from_continuations
