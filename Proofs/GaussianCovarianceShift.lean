import ActualOrthantGaussian
import EmpiricalGaussianCritical
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalThird
open Experiments Specification EmpiricalGaussian ProjectedSandwich OperatorCylinder
open GaussianOrthant (covariance_precision_bounds)
private theorem gaussian_projection_strip (t d : ℝ) (hd : 0 ≤ d) :
    (gaussianReal 0 1).real {x | |x-t|≤d} ≤ 2*(Real.sqrt (2*Real.pi))⁻¹*d := by
  have eqs : {x : ℝ | |x-t|≤d}=Set.Icc (t-d) (t+d) := by
    ext x; change |x-t|≤d ↔ _; rw [abs_le];constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [eqs,measureReal_def,gaussianReal_apply_eq_integral _ (by norm_num),
    ENNReal.toReal_ofReal (integral_nonneg (fun x => gaussianPDFReal_nonneg 0 1 x))]
  have b (x:ℝ) : gaussianPDFReal 0 1 x ≤ (Real.sqrt (2*Real.pi))⁻¹ := by
    simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.mpr;exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  apply (integral_mono (integrable_gaussianPDFReal 0 1).restrict
    (integrableOn_const.mpr (Or.inr measure_Icc_lt_top)) b).trans_eq
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith : t-d ≤ t+d),smul_eq_mul];ring


private theorem threshold_shell {p:ℕ} (P:Measure (Vec p))[IsProbabilityMeasure P]
    (v t:Vec p)(r:ℝ)(move:∀j,|v j-t j|≤r) :
    |cdf P v-cdf P t|≤∑ j,P.real {x:Vec p|abs (x j-t j)≤r} := by
  let B (j:Fin p):Set (Vec p):={x|abs (x j-t j)≤r}
  have left:lowerBox v⊆lowerBox t ∪ ⋃j,B j:=by
    intro x hx;by_cases good:x∈lowerBox t
    · exact Or.inl good
    · right;change ¬∀j,x j≤t j at good;push_neg at good
      obtain ⟨j,hj⟩:=good
      apply mem_iUnion.2;refine ⟨j,?_⟩
      change |x j-t j|≤r
      rw [abs_of_nonneg (sub_nonneg.mpr hj.le)];linarith only [hx j,(abs_le.1 (move j)).2]
  have right:lowerBox t⊆lowerBox v ∪ ⋃j,B j:=by
    intro x hx;by_cases good:x∈lowerBox v
    · exact Or.inl good
    · right;change ¬∀j,x j≤v j at good;push_neg at good
      obtain ⟨j,hj⟩:=good
      apply mem_iUnion.2;refine ⟨j,?_⟩
      change |x j-t j|≤r
      rw [abs_of_nonpos (sub_nonpos.mpr (hx j))];linarith only [hj,(abs_le.1 (move j)).1]
  have a: cdf P v≤cdf P t+∑j,P.real (B j):=(measureReal_mono left).trans
    ((measureReal_union_le ..).trans (add_le_add_left (measureReal_iUnion_fintype_le ..) _))
  have b: cdf P t≤cdf P v+∑j,P.real (B j):=(measureReal_mono right).trans
    ((measureReal_union_le ..).trans (add_le_add_left (measureReal_iUnion_fintype_le ..) _))
  exact abs_le.2 ⟨by linarith only [b],by linarith only [a]⟩


/-- Joint Lipschitz bound for a mean displacement and a covariance change.
It holds uniformly over all upper thresholds and requires standardized
coordinates only for the original Gaussian. -/
theorem gaussian_covariance_shift {p:ℕ}(A D:Matrix (Fin p) (Fin p) ℝ)
    (diag:∀i,(A*A.transpose) i i=1){κ K e d:ℝ}(kp:0<κ)(Kp:0<K)
    (sa:spectrum (A*A.transpose) κ K)(sd:spectrum (D*D.transpose) κ K)
    (ep:0≤e)(dp:0≤d)(close:∀i j,|(D*D.transpose) i j-(A*A.transpose) i j|≤e)
    (u t:Vec p)(shift:∀i,|u i-t i|≤d):
    let V:=4*mass p (K⁻¹/2)/(K⁻¹*mass p κ⁻¹)
    |cdf (factorLaw D) u-cdf (factorLaw A) t|≤V*((p:ℝ)^2*κ⁻¹^2*e)+p*(2*(sqrt (2*Real.pi))⁻¹*d) :=by
  intro V
  let R:=A*A.transpose;let S:=D*D.transpose
  have sym(B:Matrix (Fin p) (Fin p) ℝ)(i j:Fin p):(B*B.transpose) i j=(B*B.transpose) j i:=by
    simp [Matrix.mul_apply,mul_comm]
  obtain ⟨ir,_,lr,hr⟩:=covariance_precision_bounds R (sym A) kp Kp (fun x=>(sa x).1) (fun x=>(sa x).2)
  obtain ⟨is,_,ls,hs⟩:=covariance_precision_bounds S (sym D) kp Kp (fun x=>(sd x).1) (fun x=>(sd x).2)
  have diff:=inverse_perturb R S R⁻¹ S⁻¹ (sym A) ir is kp ep (fun x=>(sa x).1) (fun x=>(sd x).1) close
  have tv:=gaussian_event_variation A D R⁻¹ S⁻¹ ir is (inv_pos.mpr Kp) (inv_pos.mpr kp)
    (show 0≤(p:ℝ)^2*κ⁻¹^2*e by positivity) lr ls hr diff (lowerBox u) (lowerBox_meas u)
  have strip(i:Fin p):(factorLaw A).real {x:Vec p|abs (x i-t i)≤d}≤2*(sqrt (2*Real.pi))⁻¹*d:=by
    let E:Set ℝ:={z|abs (z-t i)≤d}
    have me:MeasurableSet E:=measurableSet_le ((measurable_id.sub_const (t i)).abs) measurable_const
    change (factorLaw A).real ((fun x:Vec p=>x i) ⁻¹' E)≤_
    rw [←map_measureReal_apply (measurable_pi_apply i) me,factorLaw_marginal A diag i]
    exact gaussian_projection_strip (t i) d dp
  have shell:|cdf (factorLaw A) u-cdf (factorLaw A) t|≤p*(2*(sqrt (2*Real.pi))⁻¹*d):=
    (threshold_shell (factorLaw A) u t d shift).trans ((Finset.sum_le_sum (fun i _=>strip i)).trans_eq (by simp))
  have triangle:=abs_add_le (cdf (factorLaw D) u-cdf (factorLaw A) u) (cdf (factorLaw A) u-cdf (factorLaw A) t)
  rw [sub_add_sub_cancel] at triangle
  rw [abs_sub_comm] at tv
  exact triangle.trans (add_le_add tv shell)

end SelfNormalized.EmpiricalThird
#print axioms SelfNormalized.EmpiricalThird.gaussian_covariance_shift
