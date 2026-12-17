import SelfNormalized.Section825RunAmp
import SelfNormalized.Section825RunBill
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

theorem rowBill_mean [NeZero n] (P:RowLaw p) (M:ℝ) (hm:momentBound P 3 M):
    let Q:=Measure.pi (fun _ :Fin n=>(P:Measure (Fin p→ℝ)))
    Integrable rowBill Q ∧ (∫ x,rowBill x ∂Q) ≤
      ((60000:ℝ)^4*(8*(1+p*M))^4)/(n:ℝ)^2 := by
  intro Q
  obtain ⟨fi,b⟩:=cube_amp_int P M hm
  have h:=distinct_mean (P:Measure (Fin p→ℝ)) (fun y=>rowAmp y^3) fi n
  refine ⟨h.1.const_mul _,?_⟩
  unfold rowBill
  rw [integral_const_mul,h.2]
  have cc : (n.choose 4:ℝ) ≤ (n:ℝ)^4 := by exact_mod_cast Nat.choose_le_pow n 4
  have a : 0 ≤ ∫ y,rowAmp y^3 ∂(P:Measure (Fin p→ℝ)):=
    integral_nonneg (fun _=>pow_nonneg (rowAmp_nn _) _)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul cc (pow_le_pow_left₀ a b 4) (by positivity) (by positivity))
    (by positivity:(0:ℝ)≤60000^4/(n:ℝ)^6)).trans_eq ?_
  have np : 0<(n:ℝ) := by exact_mod_cast NeZero.pos n
  field_simp
  <;> ring

theorem mixed_continuous (ν:ProbabilityMeasure ℝ) (ha:α∈Icc (0:ℝ) 1)
    (x:Fin n→Fin p→ℝ) (D:Finset (Fin n)) :
    Continuous (mixedFourth ν α x D) := by
  let J:=degreeSlots p 1
  let K:=degreeSlots p 2
  let Y:=rawFeature p 4
  have a : (1:ℝ)∈Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
  have b : (0:ℝ)∈Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
  have c : Continuous (pathDifferences ν Y x J K D) := by
    unfold pathDifferences
    exact continuous_finset_prod D (fun i _=>
     (plane_continuous_transform ν a Y x _ J K).sub
      (plane_continuous_transform ν b Y x _ J K))
  exact (c.mul (plane_continuous_transform ν ha Y x D J K)).comp (scaled_continuous J K n)

/-- All frequencies, all path points and both laws, against any
measurable Fourier weight with finite twelfth absolute spectral moment. -/
theorem smooth_fourth_bound (law:ν=runOneLaw ∨ ν=runTwoLaw)
    (ha:α∈Icc (0:ℝ) 1) (x:Fin n→Fin p→ℝ)
    (g:RankPlane p→ℂ) (gm:Measurable g) (μ:Measure (RankPlane p))
    (gi:Integrable (fun z=>‖g z‖*freqAmp z^12) μ):
    let F:=fun z=> ∑ D ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
      ‖g z * mixedFourth ν α x D z‖
    Integrable F μ ∧ (∫ z,F z ∂μ) ≤ rowBill x * (∫z,‖g z‖*freqAmp z^12 ∂μ) := by
  intro F
  have fst(z:RankPlane p):0≤F z:=Finset.sum_nonneg fun _ _=>norm_nonneg _
  have bd(z:RankPlane p):F z ≤ rowBill x*(‖g z‖*freqAmp z^12):=by
    unfold F
    simp_rw [norm_mul,←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (mixed_price law ha x z) (norm_nonneg _)).trans_eq (by ring)
  have fm:Measurable F:=Finset.measurable_sum _ (fun D _=>(gm.mul
    (mixed_continuous ν ha x D).measurable).norm)
  have fi : Integrable F μ := (gi.const_mul (rowBill x)).mono' fm.aestronglyMeasurable
    (ae_of_all _ fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (fst z)];exact bd z)
  exact ⟨fi,(integral_mono fi (gi.const_mul _) bd).trans_eq (integral_const_mul ..)⟩

#print axioms rowBill_mean
#print axioms smooth_fourth_bound
end SelfNormalized.TwoRunBounds
end
