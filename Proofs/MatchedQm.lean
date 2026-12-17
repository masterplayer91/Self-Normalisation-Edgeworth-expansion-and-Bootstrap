import GaussianSubtraction
import JetLift

noncomputable section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
namespace SelfNormalized.RowCoefficient
open Specification Experiments ProjectionDisk OperatorCylinder

theorem coefficientPower_beyond {a:ℕ→ℂ} (a0:a 0=0) {k d:ℕ} (hd:d<k) :
    coeffPower a k d=0 := by
  induction k generalizing d with
  | zero=>omega
  | succ k ih=>
    unfold coeffPower
    apply Finset.sum_eq_zero;intro j hj
    by_cases e:j=0
    · simp [e,a0]
    · rw [ih (d:=d-j) (by have:=Finset.mem_range.mp hj;omega),mul_zero]

theorem scalar_Qm_evaluation {p} (P:RowLaw p) (τ:ℝ) (n m d:ℕ) (dm:d≤m) (z:Slot p→ℂ):
    termsAt z (QmTerms P τ n m d)=
      scalarCompose expTaylor (fun r=>termsAt z (normalizedLog P τ n r)) d := by
  let a:=fun r=>termsAt z (normalizedLog P τ n r)
  have a0:a 0=0 := by simp [a,normalizedLog,logRow,termScale,termsAt]
  rw [compose_finite_powers _ _ a0,Fin.sum_univ_eq_sum_range (fun k=>expTaylor k*coeffPower a k d) (d+1)]
  unfold QmTerms termsAt
  rw [flat_sum_at,←List.sum_toFinset _ List.nodup_range]
  have lr:(List.range (m+1)).toFinset=Finset.range (m+1) :=by ext i; simp
  rw [lr]
  calc
    _=∑k∈Finset.range (m+1), expTaylor k * coeffPower a k d := by
      apply Finset.sum_congr rfl;intro i _
      change termsAt z (termScale _ (jetPow _ i d))=_
      rw [eval_scale,eval_jetPow]
      simp [a,expTaylor]
    _=_ :=by
      symm;apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i _ hi
      rw [coefficientPower_beyond a0 (by have:=not_lt.mp (fun h=>hi (Finset.mem_range.mpr h));omega),mul_zero]

theorem cutoffMeasurable (p:ℕ) (τ:ℝ): Measurable (cutVec (p:=p) τ) := by
  apply measurable_pi_lambda;intro i
  exact (measurable_id.piecewise (measurableSet_le _root_.continuous_abs.measurable measurable_const)
    measurable_const).comp (measurable_pi_apply i)

theorem cutoffFeatures {p} (τ:ℝ) (x:Vec p) (i:Slot p) :
    ‖feature (cutVec τ x) i‖≤|τ|+|τ|^2+1 := by
  have bd (j:Fin p) : |cutVec τ x j|≤|τ| :=by
    unfold cutVec EndpointVariance.truncate
    split_ifs with h
    · exact h.trans (le_abs_self _)
    · simp
  cases i with
  | inl j=>
    change |cutVec τ x j|≤_
    linarith [sq_nonneg |τ|,bd j]
  | inr j=>
    change |(cutVec τ x j)^2-1|≤_
    refine (abs_sub ..).trans ?_
    rw [abs_pow,abs_one]
    linarith [pow_le_pow_left₀ (abs_nonneg _) (bd j) 2,abs_nonneg τ]

theorem termsAt_append {p} (z:Slot p→ℂ) (C D:Terms p) :
    termsAt z (C++D)=termsAt z C+termsAt z D :=by simp [termsAt]

/-- The exact product-sample coefficient equals the concrete polynomial
whose coefficients are bounded free word by free word in rectanglePolynomialComparison. -/
theorem iid_QmTerms {p} (P:RowLaw p) (std:standardRows P) (τ:ℝ) (n m d:ℕ) (dm:d≤m) (z:Slot p→ℂ) :
    let Y:=cutVec (p:=p) τ
    let h:ℂ:=((Real.sqrt n)⁻¹:ℝ)
    let S:=fun x=>h*projectSlots feature z false (Y x)
    let B:=fun x=>h^2*projectSlots feature z true (Y x)
    let G:ℂ:=(n:ℂ)*h^2*(∑i,∑j,z (.inl i)*z (.inl j)*(correl P i j:ℂ))
    markedRowCoefficient (Measure.pi fun _:Fin n=>(P:Measure (Vec p))) (fun x=>∑i,S (x i))
        (fun x=>(∑i,B (x i))-G/2) d = termsAt z (QmTerms P τ n m d) := by
  intro Y h S B G
  have e:=iid_sample_logRow P Y (cutoffMeasurable p τ) (by positivity : 0≤|τ|+|τ|^2+1)
     (cutoffFeatures τ) z h n d G
  rw [scalar_Qm_evaluation P τ n m d dm z]
  refine e.trans ?_
  congr 1
  funext j
  rw [normalizedLog,eval_scale,termsAt_append]
  change _= _*(termsAt z (logRow (P.map (cutoffMeasurable p τ).aemeasurable) j)+_)
  by_cases t:j≤2
  · rw [if_pos t,eval_scale,true_log_quadratic P std z t]
    by_cases eq:j=2
    · subst j; simp only [if_pos rfl,G,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_neg,Complex.ofReal_one]
      change (n:ℂ)*h^2*_-(n:ℂ)*h^2*_/2 = (n:ℂ)*h^2*(_+ -1*(_/2))
      ring
    · simp only [if_neg eq,mul_zero,add_zero,sub_zero,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast];rfl
  · simp [t,show j≠2 by omega,termsAt,h]
end SelfNormalized.RowCoefficient
