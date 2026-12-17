import SelfNormalized.Section832Energy
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.AdaptiveSieve.Crossing
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d Y : Ω → ℝ} {R C : ℝ}
set_option maxHeartbeats 1200000

/-- Off-diagonal products only. No integrable square of a row
contribution is required. -/
def pairs (v : ι → ℝ) := ∑ i, v i*(∑ j ∈ univ.erase i, v j)

theorem pairs_nn {v : ι → ℝ} (vn : ∀ i, 0 ≤ v i) : 0 ≤ pairs v :=
  sum_nonneg fun i _ => mul_nonneg (vn _) (sum_nonneg fun j _ => vn j)

theorem fork {z : ℝ} {v : ι → ℝ} (vn : ∀ i, 0 ≤ v i) (zn : 0 ≤ z)
    (h : z ≤ ∑ i, v i) : (∃ i, z ≤ 2*v i) ∨ z^2 ≤ 2*pairs v := by
  by_cases l : ∃ i, z ≤ 2*v i
  · exact Or.inl l
  right
  push_neg at l
  refine (show z^2 ≤ (∑ i, v i)*z by rw [sq];exact mul_le_mul_of_nonneg_right h zn).trans ?_
  unfold pairs
  rw [sum_mul, mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (vn i)
  have e := add_sum_erase univ v (mem_univ i)
  linarith only [h,l i,e]

def band (d : Ω → ℝ) (s : ℝ) := {x | d x ≤ s}
def annulus (d Y : Ω → ℝ) (s t : ℝ) :=
  {x | s < d x ∧ d x ≤ t ∧ d x ^ 2 ≤ 2*Y x}

theorem one_scale (rp : 0 < R) (di : Measurable d) (yi : Integrable Y μ)
    (yn : ∀ x, 0 ≤ Y x)
    (strip : ∀ t, R ≤ t → (∫ x, (band d t).indicator Y x ∂μ) ≤ C*t*R^2)
    {s : ℝ} (sr : R ≤ s) :
    μ.real (annulus d Y s (2*s)) ≤ 4*C*R^2/s := by
  have sp := rp.trans_le sr
  let Z := (band d (2*s)).indicator Y
  have zi : Integrable Z μ := yi.indicator (measurableSet_le di measurable_const)
  have zn : ∀ x, 0 ≤ Z x := fun _ => Set.indicator_nonneg (fun x _ => yn x) _
  have z : annulus d Y s (2*s) ⊆ {x | s^2/2 ≤ Z x} := by
    rintro x ⟨u,h,l⟩
    change s^2/2 ≤ Z x
    rw [show Z x=Y x from Set.indicator_of_mem (show x ∈ band d (2*s) from h) Y]
    linarith only [pow_le_pow_left₀ sp.le u.le 2, l]
  have m := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall zn) zi (s^2/2)
  refine (measureReal_mono z).trans ?_
  apply (le_div_iff₀ sp).mpr
  apply le_of_mul_le_mul_left _ sp
  linarith only [m.trans (strip (2*s) (by linarith))]

theorem scales (rp : 0 < R) (cn : 0 ≤ C) (di : Measurable d) (yi : Integrable Y μ)
    (yn : ∀ x, 0 ≤ Y x)
    (strip : ∀ t, R ≤ t → (∫ x, (band d t).indicator Y x ∂μ) ≤ C*t*R^2)
    (k : ℕ) {s : ℝ} (sr : R ≤ s) :
    μ.real (annulus d Y s (2^k*s)) ≤ 8*C*R^2/s := by
  induction k generalizing s with
  | zero =>
    have sp := rp.trans_le sr
    have z : annulus d Y s (2^0*s) = ∅ := by
      ext x
      simp [annulus]
      intro u
      exact fun h => (not_le.mpr u h).elim
    rw [z,measureReal_empty]
    positivity
  | succ k ih =>
    have sp := rp.trans_le sr
    have sub : annulus d Y s (2^(k+1)*s) ⊆ annulus d Y s (2*s) ∪ annulus d Y (2*s) (2^k*(2*s)) := by
      rintro x ⟨u,h,l⟩
      rw [pow_succ,mul_assoc] at h
      exact (le_or_gt (d x) (2*s)).elim (fun r => Or.inl ⟨u,r,l⟩) (fun r => Or.inr ⟨r,h,l⟩)
    refine (measureReal_mono sub).trans ((measureReal_union_le ..).trans ?_)
    exact (add_le_add (one_scale rp di yi yn strip sr) (ih (by linarith : R ≤ 2*s))).trans_eq (by ring)
#print axioms fork
#print axioms scales
end OrdinaryWildThreeHalves.AdaptiveSieve.Crossing
