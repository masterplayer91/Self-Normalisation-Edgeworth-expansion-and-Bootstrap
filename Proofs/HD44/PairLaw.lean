import HD44.GaussianPair
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace GaussianPair
variable {x : Rows n p} {j k' : Fin p}

open Complex in
theorem pairLaw (hx : safe x) (j k : Fin p) (hr : |rij x j k| ≤ 1) :
    (stdPi (Fin n)).map (coords x j k) =
      (stdPi (Fin 2)).map (makePair (rij x j k)) := by
  let r := rij x j k
  haveI := isProbabilityMeasure_map (μ:=stdPi (Fin n)) (coords_meas x j k).aemeasurable
  haveI := isProbabilityMeasure_map (μ:=stdPi (Fin 2)) (make_meas (rij x j k)).aemeasurable
  apply two_ext
  intro u v
  have m : Continuous (fun z : Two => cexp ((u*z 0+v*z 1 : ℝ)*I)) := by fun_prop
  rw [integral_map (coords_meas x j k).aemeasurable m.aestronglyMeasurable,
      integral_map (make_meas _).aemeasurable m.aestronglyMeasurable]
  let a := fun i => u*prj x j i+v*prj x k i
  let b : Two := ![u+v*r,v*√(1-r^2)]
  have e (z) : u*coords x j k z 0+v*coords x j k z 1 = ∑ i,a i*z i := by
    change u*linCol x j z + v*linCol x k z = _
    rw [lin_eq,lin_eq,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intros; unfold a;ring
  have f (z) : u*makePair (rij x j k) z 0+v*makePair (rij x j k) z 1 = ∑ i,b i*z i := by
    simp [makePair,b,Fin.sum_univ_two,r];ring
  have q : 0 ≤ 1-r^2 := by
    rw [←sq_abs];nlinarith [show |r| ≤ 1 from hr,abs_nonneg r]
  have var : (∑ i,a i ^2) = ∑ i,b i^2 := by
    unfold a
    rw [var_eq hx,Fin.sum_univ_two]
    change _ = (u+v*r)^2 + (v*√(1-r^2))^2
    rw [mul_pow,Real.sq_sqrt q]
    unfold r;ring
  simp only [e,f,stdPi,pi_gauss_cf,var]

def slice (x : Rows n p) (j : Fin p) (A : Set ℝ) := linCol x j ⁻¹' A

theorem slice_mass (hx : safe x) (j : Fin p) {A : Set ℝ} (ma : MeasurableSet A) :
    (stdPi (Fin n)).real (slice x j A) = N.real A :=
  (show MeasurePreserving (linCol x j) (stdPi (Fin n)) N from
    ⟨by unfold linCol;fun_prop,col_law x j (hx j)⟩).measureReal_preimage ma.nullMeasurableSet

theorem joint (hx : safe x) (j k : Fin p) (hr : |rij x j k| ≤ 1)
    {A B : Set ℝ} (ma : MeasurableSet A)
    (sub : ∀ u : Two, u 0 ∈ A → rij x j k*u 0+√(1-rij x j k^2)*u 1 ∈ A → u 1 ∈ B) :
    (stdPi (Fin n)).real (slice x j A ∩ slice x k A) ≤ N.real A*N.real B := by
  let S := {u : Two | u 0 ∈ A ∧ u 1 ∈ A}
  have ms : MeasurableSet S :=
    (ma.preimage (measurable_pi_apply 0)).inter (ma.preimage (measurable_pi_apply 1))
  have e : slice x j A ∩ slice x k A = coords x j k ⁻¹' S := rfl
  rw [e,Measure.real,←Measure.map_apply (coords_meas _ _ _) ms,pairLaw hx j k hr,
    Measure.map_apply (make_meas _) ms]
  let R : Fin 2 → Set ℝ := ![A,B]
  have h : makePair (rij x j k) ⁻¹' S ⊆ Set.pi Set.univ R := by
    intro u hu i _
    change u 0 ∈ A ∧ rij x j k*u 0+√(1-rij x j k^2)*u 1 ∈ A at hu
    fin_cases i
    · exact hu.1
    · exact sub u hu.1 hu.2
  refine (measureReal_mono (μ:=stdPi (Fin 2)) h).trans_eq ?_
  simp [Measure.real,stdPi,Measure.pi_pi,Fin.prod_univ_two,R,N]

end GaussianPair
end HD44.Six
