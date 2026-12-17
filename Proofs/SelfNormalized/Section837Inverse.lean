import SelfNormalized.Section837Chaos
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open WildOrthantGeometry (bil)
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {u : Fin k ↪ Fin p}

/-- Column bound from the lower spectral constant. -/
theorem inv_mag (law : dataClass P M κ K) (kp : 0 < κ)
    (u : Fin k ↪ Fin p) (i j : Fin k) :
    |(blockPopulation P u)⁻¹ i j| ≤ 1/κ := by
  let S := blockPopulation P u
  let v := fun j => S⁻¹ i j
  change |S⁻¹ i j| ≤ _
  by_cases unit : IsUnit S.det
  · have prod (b : Fin k) : (∑ a, v a * S a b) = if i=b then 1 else 0 := by
      change (S⁻¹*S) i b = _
      rw [Matrix.nonsing_inv_mul S unit,Matrix.one_apply]
    have f : bil S v v = v i := by
      unfold bil
      simp_rw [←mul_assoc]
      rw [sum_comm]
      simp_rw [←sum_mul,prod]
      simp
    have lo : κ*OrdinaryWildThreeHalves.energy v ≤ v i :=
      (population_block_spectrum P law u v).1.trans_eq f
    have entry (b : Fin k) : κ*(v b)^2 ≤ v i :=
      (mul_le_mul_of_nonneg_left (single_le_sum (s:=univ)
        (f:=fun a => v a^2) (fun _ _ => sq_nonneg _) (mem_univ b)) kp.le).trans lo
    have iv : v i ≤ 1/κ := by
      by_cases pos : 0 < v i
      · apply (le_div_iff₀ kp).mpr
        apply le_of_mul_le_mul_left _ pos
        linarith only [entry i]
      exact (le_of_not_gt pos).trans (by positivity)
    change |v j| ≤ _
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    apply le_of_mul_le_mul_left _ kp
    exact (entry j).trans (iv.trans_eq (by field_simp;ring))
  rw [Matrix.nonsing_inv_apply_not_isUnit S unit,Matrix.zero_apply,abs_zero]
  positivity

theorem factor_unit (law : dataClass P M κ K)
    (fac : ∀ i j, (∑ r,F i r*F j r)=correl P i j)
    (i j : Fin p) : |F i j| ≤ 1 := by
  have a : ∑ r,(F i r)^2 = 1 := by
    simp_rw [sq]
    rw [fac]
    simpa only [sq] using (law.1 i).2.1
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,one_pow]
  exact (single_le_sum (s:=univ) (f:=fun r => (F i r)^2)
    (fun r _ => sq_nonneg _) (mem_univ j)).trans_eq a

theorem ordered_factor (law : dataClass P M κ K) (kp : 0 < κ)
    (fac : ∀ i j, (∑ r,F i r*F j r)=correl P i j)
    (u : Fin k ↪ Fin p) (kk : (k:ℝ) ≤ R) (rk : 1/κ ≤ R)
    (i : Fin k) (a : Fin p) :
    Mag R 3 (EvenFit.fitDual P u (fun j => F (u j)) i a) := by
  have ro : 1 ≤ R := (by exact_mod_cast (Nat.succ_le_of_lt (Fin.pos i) : 1 ≤ k) : (1:ℝ)≤k).trans kk
  exact mag_sum (fun j => (Mag.first ((inv_mag law kp u i j).trans rk)).times
    (Mag.first ((factor_unit law fac (u j) a).trans ro))) kk
#print axioms ordered_factor
end OrdinaryWildThreeHalves.Calibration.Endpoints
