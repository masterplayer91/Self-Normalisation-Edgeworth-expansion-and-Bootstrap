import SelfNormalized.Section825RunSelect
import SelfNormalized.Section825RunIntegrate
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1200000
variable {n p d : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u α δ a : ℝ} {Ω : Type*}

open SelfNormalized.Specification (momentBound)
variable [NeZero p] {b ρ M K U C:ℝ}

/-- The fourth-difference spectral integral is simultaneously small for
all admissible test functions, both run laws and all interpolation parameters. -/
def fourthRegular (a C U:ℝ) (m:ℕ) (x:Rows n p):Prop:=
  ∀ ν:ProbabilityMeasure ℝ, ν=runOneLaw ∨ ν=runTwoLaw →
    ∀α∈Icc (0:ℝ) 1, ∀(μ:Measure (RankPlane p)) (g:RankPlane p→ℂ),
    spectralWeight μ a m n U g →
    Integrable (fourthTotal ν α x g) μ ∧
    (∫ z,fourthTotal ν α x g z ∂μ) ≤ C*sixthWidth x

theorem regular_of_size [NeZero n] {x:Rows n p} (good:PathDamping (rawFeature p 4) a x)
    (ap:0<a) (kn:0≤K) (size:∑i,normalizedSize x i^2≤K) (un:0≤U) (m:ℕ):
    fourthRegular a (smoothCost K*(U*(expCost a m+1))) U m x:=by
  intro ν law α ha μ g wt
  obtain ⟨i,h⟩:=fourth_integrated law ha good ap un wt
  have e:=expCost_pos ap m
  exact ⟨i,(h.trans (mul_le_mul_of_nonneg_right (rowBill_width x kn size)
      (by positivity))).trans_eq (by ring)⟩

/-- Degree-four Cramér and the ordinary sixth marginal moments imply
a common exceptional probability O(n⁻²). The good-event bound is in
the random sixth-moment width required for conditional transfer. -/
theorem fourth_smooth_design (P:RowLaw p) (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (mom:momentBound P 6 M) :
    ∃ a A:ℝ, 0<a ∧ 0<A ∧ ∀ (U:ℝ), 0<U → ∀ m:ℕ, ∃ C:ℝ, 0<C ∧
    ∀ n:ℕ, ∀ [NeZero n],
      (Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))).real
        {x | ¬ fourthRegular a C U m x} ≤ A/(n:ℝ)^2 := by
  obtain ⟨K,L,kp,lp,siz⟩:=size_upper_rate P M mom
  obtain ⟨a,c,N,ap,cp,h⟩:=path_damping_design P gap bp ru
  let B:=(liftDim p 4:ℝ)^2 * (2*expCost c 2)
  have bn : 0≤B:=by have:=expCost_pos cp 2; unfold B;positivity
  refine ⟨a,(N:ℝ)^2+(B+L),ap,by positivity,?_⟩
  intro U up m
  have co : 0<smoothCost K := by
    have:=scaleFactor_pos kp.le
    unfold smoothCost
    positivity
  have g:=expCost_pos ap m
  refine ⟨smoothCost K * (U*(expCost a m+1)),by positivity,?_⟩
  intro n inst
  let Q:=Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
  by_cases large:N≤n
  · have rare: Q.real {x|¬ PathDamping (rawFeature p 4) a x} ≤ B/(n:ℝ)^2:=by
      refine (h n large).trans ?_
      have z:exp (-c*n)≤expCost c 2/(n:ℝ)^2:= by
        simpa using exp_to_power cp 0 2 n
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z (by norm_num:(0:ℝ)≤2))
        (sq_nonneg (liftDim p 4:ℝ))).trans_eq (by unfold B;ring)
    refine (measureReal_mono ?_).trans ((measureReal_union_le (μ:=Q) _ _).trans
      ((add_le_add rare (siz n)).trans ?_))
    · intro x bad
      by_contra b
      have d:PathDamping (rawFeature p 4) a x:=Classical.byContradiction
        fun u=>b (Or.inl u)
      have s:∑i,normalizedSize x i^2≤K:=le_of_not_ge fun u=>b (Or.inr u)
      exact bad (regular_of_size d ap kp.le s up.le m)
    rw [←add_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  letI : IsProbabilityMeasure Q:=Measure.pi.instIsProbabilityMeasure _
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  refine (measureReal_le_one (μ:=Q)).trans ((one_le_div (by positivity)).mpr ?_)
  exact (pow_le_pow_left₀ np.le (Nat.cast_le.mpr (le_of_not_ge large)) 2).trans
    (le_add_of_nonneg_right (by positivity))

#print axioms fourth_smooth_design
end SelfNormalized.TwoRunBounds
end
