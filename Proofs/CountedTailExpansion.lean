import CountedGaussianTail
namespace SelfNormalized.CountedTailExpansion
open MeasureTheory ProbabilityTheory Real Finset CountedSampling CountedGaussianTail DeletedGaussianTail PositiveScalar
open scoped ENNReal NNReal
noncomputable section

def mixed (n:ℕ) (ν:Measure ℝ) (u v:ℝ≥0) (x:ℝ):ℝ :=
 (tail (fun _:Fin n=>(v:ℝ≥0∞) • ν+(u:ℝ≥0∞) • gaussianReal 0 1) x).toReal
def fixed (n k:ℕ) (ν:Measure ℝ) (x:ℝ):ℝ := (tail (blocks (gaussianReal 0 1) ν n k) x).toReal

theorem expansion (n:ℕ) (hn:1≤n) (ν:Measure ℝ) [IsProbabilityMeasure ν] (u v:ℝ≥0) (x:ℝ) :
 mixed n ν u v x = (u:ℝ)^n*fixed n 0 ν x +
   (n:ℝ)*v*(u:ℝ)^(n-1)*fixed n 1 ν x +
   ∑ j∈range (n-1),(n.choose (j+2):ℝ)*(v:ℝ)^(j+2)*(u:ℝ)^(n-(j+2))*fixed n (j+2) ν x := by
  unfold mixed
  rw [by_count,ENNReal.toReal_sum]
  · simp only [weight,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal,ENNReal.toReal_natCast]
    change ∑ k∈range (n+1),(n.choose k:ℝ)*((v:ℝ)^k*(u:ℝ)^(n-k))*fixed n k ν x=_
    rw [show n+1=2+(n-1) by omega,Finset.sum_range_add]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.choose_zero_right,Nat.choose_one_right,
      Nat.cast_one,pow_zero,pow_one,Nat.sub_zero,one_mul,zero_add]
    congr 1
    · ring
    · apply sum_congr rfl;intro j _;rw [Nat.add_comm 2 j];ring
  · intro k _
    apply ENNReal.mul_ne_top
    · unfold weight;exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (ENNReal.pow_ne_top (by simp)))
    · unfold tail;apply measure_ne_top

theorem zero_common (n:ℕ) (ν τ:Measure ℝ) (x:ℝ) : fixed n 0 ν x=fixed n 0 τ x := by
  unfold fixed
  congr 2
  funext i
  cases i with
  | inl i => rfl
  | inr i => exact Fin.elim0 i

/-- Quantitative cancellation of the unmarked columns for the full iid experiments.
The absolute error is bounded at the Gaussian tail scale even when the no-mark
Gaussian approximation error is larger than the separation being tested. -/
theorem separation (n:ℕ) (hn:1≤n) (ν τ:Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    (u v:ℝ≥0) (uv:(u:ℝ)=1-(v:ℝ)) {x:ℝ} (x1:1≤x) (small:n*(v:ℝ)*exp 1≤1/2)
    (size:6+16*shapeConstant+200*shapeConstant*(1+x^4)+x^2≤n) :
 |(mixed n ν u v x-mixed n τ u v x) -
  (n:ℝ)*v*(u:ℝ)^(n-1)*(fixed n 1 ν x-fixed n 1 τ x)| ≤
  2*MarkedSampleDeletion.constant*Q x*((n:ℝ)*v*exp 1)^2 := by
  have hp : (v:ℝ) ≤ 1 := sub_nonneg.mp (uv ▸ u.property)
  let R:=fun (η:Measure ℝ)=> ∑ j∈range (n-1),(n.choose (j+2):ℝ)*(v:ℝ)^(j+2)*(u:ℝ)^(n-(j+2))*fixed n (j+2) η x
  have pos (η):0≤R η:=by unfold R fixed;positivity
  have bound (η:Measure ℝ) [IsProbabilityMeasure η]:R η≤_ :=
    (by dsimp [R,fixed];rw [uv];exact multiple n η x1 v.property hp small size :
      R η ≤ 2*MarkedSampleDeletion.constant*Q x*((n:ℝ)*v*exp 1)^2)
  rw [expansion n hn ν,expansion n hn τ,zero_common n ν τ]
  have eq : ((u:ℝ)^n*fixed n 0 τ x+(n:ℝ)*v*(u:ℝ)^(n-1)*fixed n 1 ν x+R ν-((u:ℝ)^n*fixed n 0 τ x+(n:ℝ)*v*(u:ℝ)^(n-1)*fixed n 1 τ x+R τ))-(n:ℝ)*v*(u:ℝ)^(n-1)*(fixed n 1 ν x-fixed n 1 τ x)=R ν-R τ := by ring
  rw [eq]
  have h₁:=bound ν
  have h₂:=bound τ
  rw [abs_le]
  constructor <;> linarith [pos τ,pos ν]
end
end SelfNormalized.CountedTailExpansion
#print axioms SelfNormalized.CountedTailExpansion.separation
