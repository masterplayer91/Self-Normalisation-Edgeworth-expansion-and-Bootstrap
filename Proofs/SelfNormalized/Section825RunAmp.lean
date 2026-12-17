import SelfNormalized.Section825RunSlots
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
variable [NeZero p]

theorem cube_amp (x : Fin p→ℝ) :
    rowAmp x^3 ≤ 8*(1+∑ j,|x j|^3) := by
  obtain ⟨j,h,e⟩:= Finset.exists_mem_eq_sup' (s:=Finset.univ) Finset.univ_nonempty (fun j=>|x j|)
  have l : |x j|^3 ≤ ∑ i,|x i|^3 := Finset.single_le_sum (f:=fun i=>|x i|^3) (fun _ _=>by positivity) h
  have g : rawSize x=|x j|:=e
  rw [rowAmp,g]
  rcases le_total |x j| 1 with b|b
  · linarith only [pow_le_pow_left₀ (by positivity:0≤1+|x j|) (by linarith:1+|x j|≤1+1) 3,
      show 0≤∑ j,|x j|^3 by positivity]
  linarith only [pow_le_pow_left₀ (by positivity:0≤1+|x j|) (by linarith:1+|x j|≤|x j|+|x j|) 3,l]

theorem cube_amp_int (P:RowLaw p) (M:ℝ) (hm:momentBound P 3 M) :
    let μ:Measure (Fin p→ℝ):=P
    Integrable (fun x=>rowAmp x^3) μ ∧
    (∫x,rowAmp x^3 ∂μ) ≤ 8*(1+p*M) := by
  intro μ
  have m (j:Fin p):Integrable (fun x:Fin p→ℝ=>|x j|^3) μ ∧
      (∫x,|x j|^3 ∂μ)≤M:=by
    have z:=hm j
    rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num] at z
    simpa only [Real.rpow_natCast] using z
  have a : Integrable (fun x=>∑ j, |x j|^3) μ:=integrable_finset_sum _ (fun j _=>(m j).1)
  have f : Integrable (fun x=>8*(1+∑ j,|x j|^3)) μ:=((integrable_const _).add a).const_mul _
  have fi : Integrable (fun x=> rowAmp x^3) μ:=by
    refine f.mono' ((measurable_const.add (raw_height_meas p)).pow_const 3).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (rowAmp_nn _) _)]
    exact cube_amp x
  refine ⟨fi,(integral_mono fi f cube_amp).trans ?_⟩
  rw [integral_const_mul,integral_add (integrable_const _) a,integral_const,
    measureReal_univ_eq_one,one_smul,integral_finset_sum _ (fun j _=>(m j).1)]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num)
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun j _=>(m j).2)).trans_eq (by simp)

theorem third_of_six (P:RowLaw p) (M:ℝ) (hm:momentBound P 6 M):
    momentBound P 3 (1+M):=by
  intro j
  obtain ⟨i,b⟩:=hm j
  have l(x:Fin p→ℝ):|x j|^(3:ℝ)≤1+|x j|^(6:ℝ):=by
    rw [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.rpow_natCast]
    nlinarith [sq_nonneg (|x j|^3-1),sq_nonneg (|x j|^3)]
  have i1 : Integrable (fun x=>1+|x j|^(6:ℝ)) (P:Measure (Fin p→ℝ)):=(integrable_const _).add i
  have h : Integrable (fun x=>|x j|^(3:ℝ)) (P:Measure (Fin p→ℝ)):=by
    refine i1.mono' ((measurable_pi_apply j).abs.pow_const (3:ℝ)).aestronglyMeasurable ?_
    exact ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤|x j|^(3:ℝ))];exact l _
  refine ⟨h,(integral_mono h i1 l).trans ?_⟩
  rw [integral_add (integrable_const _) i,integral_const,measureReal_univ_eq_one,one_smul]
  exact add_le_add le_rfl b
end SelfNormalized.TwoRunBounds
end
