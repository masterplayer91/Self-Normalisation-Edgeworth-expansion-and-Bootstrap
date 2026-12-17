import SmoothEmpiricalRate
import FourMarkBudget

open MeasureTheory Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.BootstrapInterpolation
open EmpiricalCalibration
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
variable [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω]

private theorem abs_smooth_iter (P : Measure E) [IsProbabilityMeasure P] (f : Test E)
    {M : ℝ} (hf : ∀ y, |f.value y| ≤ M) (n : ℕ) (x : E) :
    |((step P)^[n] f).value x| ≤ M := by
  rw [iid_integral]
  simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using
    norm_integral_le_of_norm_le_const
      (μ := Measure.pi fun _ : Fin n => P)
      (f := fun y : Fin n → E => f.value (x + ∑ i,y i))
      (C := M) (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hf (x + ∑ i,y i))

/-- The exact four-row replacement for a smooth common test has a log-free
sixth-moment bound. In particular there is no smoothness hypothesis on any
intermediate product law, discrete or continuous. The factor H is a norm
of the test itself. The first four terms are the actual row differences. -/
theorem smooth_four_row_replacement (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : Marks Ω E) (me : MeasMarks m)
    (P G : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure G]
    (mp : μ.map (m.r true) = P) (mg : μ.map (m.r false) = G)
    (mt : MatchedPrimitives μ m) (iJ : ∀b,Integrable (m.J b) μ)
    (W : Ω → ℝ) (wp : ∀ x, 0 ≤ W x) (wi : ∀k:ℕ,k≤6 → Integrable (fun y=>W y^k) μ)
    (n : ℕ) (nn : 4 ≤ n) (f : Test E) (x : E) {h C H : ℝ}
    (sc : (n:ℝ)*h^2=1) (H0 : 0≤H) (sm : ContDiff ℝ 12 f.value)
    (der : ∀j≤12,∀y,‖iteratedFDeriv ℝ j f.value y‖≤H)
    (cost : (∫y,m.Jsum y ∂μ)≤(C*(∫y,W y^3 ∂μ))*h^3) :
    |(∫y:Fin n→E,f.value (x+∑i,y i) ∂Measure.pi (fun _=>P)) -
      ∑j∈range 4,(n.choose j:ℝ)*((step G)^[n-j] ((defect P G)^[j] f)).value x| ≤
      (H*C^4)*(∫y,W y^2 ∂μ)^3*(∫y,W y^6 ∂μ)/(n:ℝ)^2 := by
  have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  let M := fun k : ℕ => ∫y,W y^k ∂μ
  let D := H*(C*(M 3))^4*h^12
  have d0 : 0≤D := by dsimp only [D]; positivity
  have amount (z:E) : |((defect P G)^[4] f).value z| ≤ D :=
    four_defect_smooth μ m me P G mp mg mt iJ f H0 sm der cost z
  have strictBound := row_replacement_bound P G n 4 nn f x d0 (fun j _=>
    abs_smooth_iter P _ (abs_smooth_iter G _ amount _) j x)
  rw [iid_integral] at strictBound
  have choose : (n.choose 4:ℝ)≤(n:ℝ)^4 := by exact_mod_cast Nat.choose_le_pow n 4
  have ps : (n:ℝ)^6*h^12=1 := by
    calc _=((n:ℝ)*h^2)^6 := by ring
         _=1 := by rw [sc]; norm_num
  have lift : (M 3)^4≤(M 2)^3*M 6 := four_cubic_moments μ W wp wi
  calc _≤(n:ℝ)^4*D := strictBound.trans (mul_le_mul_of_nonneg_right choose d0)
       _=(H*C^4)*(M 3)^4/(n:ℝ)^2 := by
         apply (eq_div_iff (pow_ne_zero _ np.ne')).2
         calc _ = (H*C^4)*(M 3)^4*((n:ℝ)^6*h^12) := by dsimp only [D]; ring
              _ = _ := by rw [ps,mul_one]
       _≤_ := by
         apply div_le_div_of_nonneg_right _ (sq_nonneg _)
         simpa only [mul_assoc] using mul_le_mul_of_nonneg_left lift (show 0≤H*C^4 by positivity)

end SelfNormalized.BootstrapInterpolation
#print axioms SelfNormalized.BootstrapInterpolation.smooth_four_row_replacement
