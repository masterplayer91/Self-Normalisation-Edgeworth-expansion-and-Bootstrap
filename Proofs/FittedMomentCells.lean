import AffineMomentTransfer
import CorrectedFaceMarks
import UniformScatterDerivative
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification OrdinaryCLT EmpiricalPrice EmpiricalGaussian
variable {p:ℕ}
def quadPart (z:Vec (faceCount p)):Entries p:=fun i j=>z (faceSlot p (.inl (i,j)))
def cubePart (z:Vec (faceCount p)):Tensor3 p:=fun i j k=>z (faceSlot p (.inr (.inl (i,j,k))))
def meanPart (z:Vec (faceCount p)):Vec p:=fun i=>z (faceSlot p (.inr (.inr i)))
theorem split_face_load (z:Vec (faceCount p)):
    faceLoad z=putEntries (quadPart z)+putTensor (cubePart z)+putMean (meanPart z):=by
  ext <;>simp [faceLoad,putMean,putTensor,putEntries,quadPart,cubePart,meanPart]

variable {Ω:Type*}[MeasurableSpace Ω]
/-- Separate the degree-three centered mark before taking its operator norm:
the common bound on all marks would erase one power of h from the remainder. -/
theorem fitted_cell_bounds (μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec p)(r:Ω→ℝ)(mx:Measurable X)
    {h K:ℝ}(hp:0<h)(kp:0≤K)(rx:∀v,1≤r v ∧ ‖X v‖≤r v)
    (ir:∀j:ℕ,Integrable (fun v=>r v^j) μ)(e2:(∫z,r z^2 ∂μ)≤K)
    (mean:∀j,∫z,X z j ∂μ=0):
    let Y:=centeredFaceCell μ X h
    (∀v,‖Y v‖≤(3+K)*r v^2) ∧
    (∀v,‖quadPart (Y v)‖≤(3+K)*r v^2) ∧
    (∀v,‖cubePart (Y v)‖≤h*(r v^3+∫z,r z^3 ∂μ)) ∧ (∀v,meanPart (Y v)=X v):=by
  intro Y
  have rp(w):0≤r w:=zero_le_one.trans (rx w).1
  have r2(w):1≤r w^2:=one_le_pow₀ (rx w).1
  have sx(w):‖X w‖^2≤r w^2:=pow_le_pow_left₀ (norm_nonneg _) (rx w).2 _
  have extb(i)(w):|faceCell true h (X w) i|≤1+r w^2:=(faceCell_control hp.le (X w) i).trans (by linarith only [sx w])
  have mf(i):Measurable (fun w=>faceCell true h (X w) i):=(measurable_pi_apply i).comp ((faceCell_meas true h).comp mx)
  have intb(i):|meanFaceCell μ X h i|≤1+K:=by
    apply (abs_integral_le_integral_abs ..).trans
    have ib:Integrable (fun w=>1+r w^2) μ:=(integrable_const _).add (ir 2)
    have ia:Integrable (fun w=>|faceCell true h (X w) i|) μ:=ib.mono' (mf i).abs.aestronglyMeasurable
      (ae_of_all _ (fun w=>by rw [Real.norm_eq_abs,abs_abs];exact extb i w))
    exact (integral_mono ia ib (extb i)).trans (by rw [integral_add (integrable_const _) (ir 2),integral_const,measureReal_univ_eq_one,one_smul];linarith)
  have yb(w):‖Y w‖≤(3+K)*r w^2:=by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2;intro i
    change |faceCell true h (X w) i-meanFaceCell μ X h i|≤_
    apply (abs_sub ..).trans
    nlinarith only [extb i w,intb i,r2 w,mul_le_mul_of_nonneg_left (r2 w) kp]
  refine ⟨yb,?_,?_,?_⟩
  · intro w;apply le_trans _ (yb w);apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2;intro i
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2;intro j;exact norm_le_pi_norm (Y w) (faceSlot p (.inl (i,j)))
  · have sp:0≤∫w,r w^3 ∂μ:=integral_nonneg (fun w=>pow_nonneg (rp w) _)
    have cm(i j k)(w):|faceCell true h (X w) (faceSlot p (.inr (.inl (i,j,k))))|≤h*r w^3:=by
      simp only [faceCell,Equiv.symm_apply_apply,Bool.true_and,decide_eq_true_eq];split
      · simp only [abs_zero];exact mul_nonneg hp.le (pow_nonneg (rp w) _)
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos hp]
      have a(t):|X w t|≤r w:=(abs_coord _ _).trans (rx w).2
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (a i) hp.le) (a j) (abs_nonneg _) (mul_nonneg hp.le (rp w)))
        (a k) (abs_nonneg _) (mul_nonneg (mul_nonneg hp.le (rp w)) (rp w))).trans_eq (by ring)
    have im(i j k):|meanFaceCell μ X h (faceSlot p (.inr (.inl (i,j,k))))|≤h*(∫w,r w^3 ∂μ):=by
      let v:=faceSlot p (.inr (.inl (i,j,k)))
      have ib:Integrable (fun w=>h*r w^3) μ:=(ir 3).const_mul _
      have ia:Integrable (fun w=>|faceCell true h (X w) v|) μ:=ib.mono' (mf v).abs.aestronglyMeasurable
        (ae_of_all _ (fun w=>by rw [Real.norm_eq_abs,abs_abs];exact cm i j k w))
      exact (abs_integral_le_integral_abs ..).trans ((integral_mono ia ib (cm i j k)).trans_eq (integral_const_mul ..))
    intro w
    have nn:0≤h*(r w^3+∫z,r z^3 ∂μ):=mul_nonneg hp.le (add_nonneg (pow_nonneg (rp w) _) sp)
    apply (pi_norm_le_iff_of_nonneg nn).2;intro i
    apply (pi_norm_le_iff_of_nonneg nn).2;intro j
    apply (pi_norm_le_iff_of_nonneg nn).2;intro k
    change |faceCell true h (X w) _-meanFaceCell μ X h _|≤_
    exact (abs_sub ..).trans ((add_le_add (cm i j k w) (im i j k)).trans_eq (by ring))
  · intro w;ext i;change faceCell true h (X w) _-∫z,faceCell true h (X z) _ ∂μ=_
    simp only [faceCell,Equiv.symm_apply_apply,mean,sub_zero]
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.fitted_cell_bounds
