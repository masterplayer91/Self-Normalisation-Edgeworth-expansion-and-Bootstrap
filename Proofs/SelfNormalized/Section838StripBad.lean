import SelfNormalized.Section838StripPriced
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
set_option maxHeartbeats 680000
open Set

variable [NeZero n] [NeZero p]

def small_denominator (n p : ℕ) (s : ℝ) :=
  {x : Rows n p | ∃ j : Fin p,columnNorm x j < √n*(1-1/s^2)}

def large_entry (n p : ℕ) (r s : ℝ) :=
  {x : Rows n p | ∃ j : Fin p,s-margin p s ≤ component x j ∧
      ∃ i : Fin n,r*√n/√(logSize n p) < |x i j|}

/-- The exceptional term under a zero tilt vanishes, including for negative
central levels. -/
theorem no_exception (r s : ℝ) : low_projection n p r 0 0 s = ∅ := by
  ext x
  simp [low_projection,proj]

/-- At a positive high level, only a small empirical denominator or an
oversized observation in an active column can defeat the change of measure.
Both tests are deterministic original-sample events. -/
theorem exception_cover (ss : 1 < s) (ms : margin p s ≤ s) (r : ℝ) :
    low_projection n p r s (s^2-(1+s*margin p s)) s ⊆
      small_denominator n p s ∪ large_entry n p r s := by
  rintro x ⟨j,high,low⟩
  by_cases hn : columnNorm x j < √n*(1-1/s^2)
  · exact Or.inl ⟨j,hn⟩
  apply Or.inr
  refine ⟨j,high,?_⟩
  by_contra! good
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have mp := sqrt_pos.mpr np
  have sp := zero_lt_one.trans ss
  have qp : 0 < densityScale p := by unfold densityScale; positivity
  have nn : 0 ≤ margin p s := by unfold margin; positivity
  have h1 : 1/s^2 < 1 := (div_lt_one (by positivity)).mpr (one_lt_pow₀ ss (by decide : 2 ≠ 0))
  have yp := sub_pos.mpr h1
  have cp := (mul_pos mp yp).trans_le (le_of_not_gt hn)
  have clean (i : Fin n) : cut (r*√n/√(logSize n p)) (x i j) = x i j := if_pos (good i)
  have eq : proj n r s j x = (s/√n)*(component x j*columnNorm x j) := by
    unfold proj component
    simp_rw [clean]
    rw [div_mul_cancel₀ _ cp.ne',mul_sum]
  have lower : s^2-(1+s*margin p s) ≤ (s/√n)*((s-margin p s)*(√n*(1-1/s^2))) := by
    have h : (s/√n)*((s-margin p s)*(√n*(1-1/s^2))) =
        s^2-(1+s*margin p s)+margin p s/s := by
      field_simp [mp.ne',sp.ne']
      <;> ring
    rw [h]
    exact le_add_of_nonneg_right (div_nonneg nn sp.le)
  rw [eq] at low
  exact (not_lt_of_ge (lower.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul high (le_of_not_gt hn) (mul_nonneg mp.le yp.le)
      ((sub_nonneg.mpr ms).trans high)) (div_nonneg sp.le mp.le)))) low

#print axioms no_exception
#print axioms exception_cover
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
