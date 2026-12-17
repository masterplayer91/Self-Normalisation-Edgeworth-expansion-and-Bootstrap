import HD44.MarkLFCauchy
import HD44.WXCauchy
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace High
variable {E Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℂ}
variable {A B C H R U X Y L : ℝ} {n p : ℕ}

theorem extract_one (hf : Bdd f) (hg : Bdd g)
    {p : ℂ → ℂ} (dp : Differentiable ℂ p)
    (rp : 0 < R)
    (h : ∀ z : ℂ, ‖z‖ ≤ R → ‖(∫ x,f x * Complex.exp (z*g x) ∂μ) - p z‖ ≤ B) :
    ‖(∫ x,f x * g x ∂μ) - deriv p 0‖ ≤ B/R := by
  let F := fun z : ℂ => ∫ x,f x * Complex.exp (z*g x) ∂μ
  have hm : Differentiable ℂ F := fun z => (MarkLF.mark_deriv hf hg z).differentiableAt
  have d : deriv F 0 = ∫ x,f x * g x ∂μ := by
    simpa [F] using (MarkLF.mark_deriv (μ:=μ) hf hg 0).deriv
  rw [←d,←deriv_sub (hm _) (dp _)]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le rp (hm.sub dp).diffContOnCl
  intro z hz
  exact h z (le_of_eq (by simpa [Metric.mem_sphere] using hz))

variable {P : (ι → ℂ) → ℂ}

theorem line_deriv (dp : Differentiable ℂ P) (x v : ι → ℂ) :
    deriv (fun z : ℂ => P (x + z • v)) 0 = (fderiv ℂ P x) v := by
  let line := fun z : ℂ => x + z • v
  have d : HasDerivAt line v 0 := by
    simpa [line] using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add x
  simpa only [line,Function.comp_def,zero_smul,add_zero] using
    ((dp (line 0)).hasFDerivAt.comp_hasDerivAt 0 d).deriv

variable {G : ι → Ω → ℂ}

def unitVec (i : ι) : ι → ℂ := Pi.single i 1

theorem shift_w (s : Finset ι) (i : ι) (hi : i ∉ s)
    (z : ι → ℂ) (hz : ∀ j, ‖z j‖ ≤ R) {u : ℂ} (hu : ‖u‖ ≤ R) :
    ∃ w : ι → ℂ, (∀ j, ‖w j‖ ≤ R) ∧
      (∑ j ∈ insert i s, w j • unitVec j) =
        (∑ j ∈ s,z j • unitVec j) + u • unitVec i ∧
      ∀ x, (∑ j ∈ insert i s, w j * G j x) = (∑ j ∈ s,z j * G j x) + u * G i x := by
  let w := Function.update z i u
  have e (j : ι) (hj : j ∈ s) : w j = z j :=
    Function.update_of_ne (by rintro rfl;contradiction) _ _
  refine ⟨w,?_,?_,?_⟩
  · intro j
    by_cases h : j = i
    · simpa [w,h] using hu
    · simpa [w,h] using hz j
  · rw [sum_insert hi,show w i = u from Function.update_self ..,add_comm]
    exact congrArg (· + u • unitVec i) (sum_congr rfl fun j hj => by rw [e j hj])
  · intro x
    rw [sum_insert hi,show w i = u from Function.update_self ..,add_comm]
    exact congrArg (· + u * G i x) (sum_congr rfl fun j hj => by rw [e j hj])

theorem extract_aux (hf : Bdd f) (hg : ∀ i, Bdd (G i)) (dp : ContDiff ℂ ∞ P)
    (rp : 0 < R) (up : 0 < U) (s : Finset ι)
    (h : ∀ z : ι → ℂ, (∀ j, ‖z j‖ ≤ R) →
      ‖(∫ x,f x * Complex.exp (∑ j ∈ s,z j*G j x) ∂μ) - P (∑ j ∈ s,z j • unitVec j)‖ ≤ B)
    (k : ∀ z : ι → ℂ, (∀ j, ‖z j‖ ≤ U) → ‖P (∑ j ∈ s,z j • unitVec j)‖ ≤ C) :
    ‖∫ x,f x * (∏ j ∈ s,G j x) ∂μ‖ ≤ B/R^s.card + C/U^s.card := by
  induction s using Finset.induction_on generalizing f P B C with
  | empty =>
    have bh : ‖(∫ x,f x ∂μ) - P 0‖ ≤ B := by simpa using h (fun _ => 0) (by simp [rp.le])
    have ck : ‖P 0‖ ≤ C := by simpa using k (fun _ => 0) (by simp [up.le])
    simp only [prod_empty,mul_one,card_empty,pow_zero,div_one]
    refine le_of_eq_of_le (congrArg norm (sub_add_cancel (∫ x,f x ∂μ) (P 0)).symm) ?_
    exact (norm_add_le ..).trans (add_le_add bh ck)
  | @insert i s hi ih =>
    let P' := fun x => (fderiv ℂ P x) (unitVec i)
    have dp' : ContDiff ℂ ∞ P' :=
      (dp.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
    have df : Differentiable ℂ P := dp.differentiable (by simp)
    have dl (x : ι → ℂ) : Differentiable ℂ (fun z : ℂ => P (x + z • unitVec i)) :=
      df.comp (show Differentiable ℂ (fun z : ℂ => x + z • unitVec i) by fun_prop)
    simp only [prod_insert hi,card_insert_of_not_mem hi,pow_succ',←div_div,←mul_assoc]
    refine ih (hf.mul (hg i)) dp' ?_ ?_
    · intro z hz
      let base := fun x => f x * Complex.exp (∑ j ∈ s,z j*G j x)
      let v := ∑ j ∈ s,z j • unitVec j
      have hb : Bdd base := hf.mul (Bdd.sum (h:=fun j x => z j*G j x)
        (fun j => (Bdd.const _).mul (hg j)) s).ex
      have e (x : Ω) : f x*G i x*Complex.exp (∑ j ∈ s,z j*G j x) = base x*G i x := by
        unfold base;ring
      simp_rw [e]
      change ‖(∫ x,base x * G i x ∂μ) - (fderiv ℂ P v) (unitVec i)‖ ≤ _
      rw [←line_deriv df]
      refine extract_one hb (hg i) (dl v) rp ?_
      intro u hu
      obtain ⟨w,hw,we,wm⟩ := shift_w (G:=G) s i hi z hz hu
      have hw' := h w hw
      simp_rw [we,wm,Complex.exp_add,←mul_assoc] at hw'
      exact hw'
    · intro z hz
      let v := ∑ j ∈ s,z j • unitVec j
      change ‖(fderiv ℂ P v) (unitVec i)‖ ≤ _
      rw [←line_deriv df]
      apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le up (dl v).diffContOnCl
      intro u hu
      obtain ⟨w,hw,we,_⟩ := shift_w (G:=G) s i hi z hz
        (u:=u) (le_of_eq (by simpa [Metric.mem_sphere] using hu))
      have h₁ := k w hw
      rw [we] at h₁
      exact h₁

end High
end HD44.Six.Counts.SparseRank.Pop
