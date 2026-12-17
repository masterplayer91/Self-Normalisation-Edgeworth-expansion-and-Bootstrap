import SelfNormalized.Section827PopWave
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

variable [NeZero p]

def variance (P:RowLaw p) (n:ℕ) (z:RankPlane p):ℝ:=
  ∫x,lin n z x^2 ∂(P:Measure (Fin p→ℝ))

def drift (P:RowLaw p) (n:ℕ) (z:RankPlane p):ℝ:=
  ∫x,quad n z x ∂(P:Measure (Fin p→ℝ))

def base (P:RowLaw p) (n:ℕ) (z:RankPlane p):ℂ:=
  Complex.exp (↑(-variance P n z/2:ℝ)+↑(drift P n z)*Complex.I)

def size (P:RowLaw p):ℝ:=∫x,rowAmp x^3 ∂(P:Measure (Fin p→ℝ))

theorem amp1 (x:Fin p→ℝ):1≤rowAmp x:=by
  have k:0≤rawSize x:=(abs_nonneg _).trans
    (Finset.le_sup' (fun j=>|x j|) (Finset.mem_univ (Classical.arbitrary _)))
  exact le_add_of_nonneg_right k

theorem amp_int (hm:momentBound P 3 M):
    Integrable (fun x=>rowAmp x^3) (P:Measure (Fin p→ℝ)):=(cube_amp_int P M hm).1

theorem size1 (hm:momentBound P 3 M):1≤size P:=by
  have k:=integral_mono (integrable_const (1:ℝ)) (amp_int hm) (fun x=>one_le_pow₀ (amp1 x))
  simpa using k

theorem lin_center (std:standardRows P) (hm:momentBound P 3 M) (n:ℕ) (z:RankPlane p):
    Integrable (lin n z) (P:Measure (Fin p→ℝ)) ∧ (∫x,lin n z x ∂(P:Measure (Fin p→ℝ)))=0:=by
  let μ:Measure (Fin p→ℝ):=P
  have jm(j:Fin p):Integrable (fun x=>x j) μ:=by
    refine (amp_int hm).mono' (measurable_pi_apply j).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact (rowAmp_le x j).trans (le_self_pow₀ (amp1 x) (by decide:3≠0))
  have q(i:degreeSlots p 1):Integrable (rawFeature p 4 i) μ ∧
      (∫x,rawFeature p 4 i x ∂μ)=0:=by
    obtain ⟨j,rfl⟩:=linearSlot_surj p i
    rw [show rawFeature p 4 (linearSlot j)=(fun x=>x j) from funext (raw_linearSlot j)]
    exact ⟨jm j,(std j).1⟩
  have term(i:degreeSlots p 1):= (q i).1.const_mul (z.1 i)
  refine ⟨(integrable_finset_sum _ (fun i _=>term i)).div_const _,?_⟩
  unfold lin
  rw [integral_div,integral_finset_sum _ (fun i _=>term i)]
  simp_rw [integral_const_mul]
  change (∑ i:degreeSlots p 1, z.1 i * (∫ x,rawFeature p 4 i x ∂μ))/√(n:ℝ)=0
  simp_rw [show ∀i:degreeSlots p 1,(∫x,rawFeature p 4 i x ∂μ)=0
    from fun i=>(q i).2]
  simp

theorem second_terms (hm:momentBound P 3 M) (n:ℕ) (z:RankPlane p):
    let μ:Measure (Fin p→ℝ):=P
    let r:=freqAmp z/√(n:ℝ)
    Integrable (fun x=>lin n z x^2) μ ∧ Integrable (quad n z) μ ∧
    0≤variance P n z ∧ variance P n z≤(r*size P)^2 ∧ |drift P n z|≤(r*size P)^2:=by
  intro μ r
  let f:=fun x:Fin p→ℝ=>r^2*rowAmp x^3
  have i:Integrable f μ:=(amp_int hm).const_mul _
  have bd(x):lin n z x^2≤f x ∧ |quad n z x|≤f x:=by
    obtain ⟨l,t⟩:=low_slots x z n
    have a:(freqAmp z*rowAmp x/√(n:ℝ))^2 ≤ f x:=by
      rw [mul_div_right_comm,mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (amp1 x) (by decide:2≤3)) (sq_nonneg _)
    refine ⟨le_trans ?_ a,t.trans a⟩
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) l _
  have ei:(∫x,f x ∂μ)≤(r*size P)^2:=by
    unfold f;rw [integral_const_mul,mul_pow]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (size1 hm) (by decide:2≠0)) (sq_nonneg _)
  have li:Integrable (fun x=>lin n z x^2) μ:=by
    refine i.mono' ((lin_meas n z).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (bd x).1
  have qi:Integrable (quad n z) μ:= i.mono' (quad_meas n z).aestronglyMeasurable
    (ae_of_all _ fun x=>by rw [Real.norm_eq_abs];exact (bd x).2)
  exact ⟨li,qi,integral_nonneg (fun _=>sq_nonneg _),
    (integral_mono li i (fun x=>(bd x).1)).trans ei,
    (abs_integral_le_integral_abs).trans ((integral_mono qi.abs i (fun x=>(bd x).2)).trans ei)⟩

#print axioms lin_center
#print axioms second_terms
end SelfNormalized.TwoRunBounds.Pop
end
