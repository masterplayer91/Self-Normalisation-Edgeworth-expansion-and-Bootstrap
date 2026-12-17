import PhysicalThreeJet
open Real Set Finset
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
private def quinticJet (v:ℕ→ℝ) : ℕ→ℝ→ℝ
  | 0, x => v 0+v 1*x^1 / 1+v 2*x^2 / 2+v 3*x^3 / 6+v 4*x^4 / 24+v 5*x^5 / 120
  | 1, x => v 1+v 2*x^1 / 1+v 3*x^2 / 2+v 4*x^3 / 6+v 5*x^4 / 24
  | 2, x => v 2+v 3*x^1 / 1+v 4*x^2 / 2+v 5*x^3 / 6
  | 3, x => v 3+v 4*x^1 / 1+v 5*x^2 / 2
  | 4, x => v 4+v 5*x^1 / 1
  | 5, x => v 5
  | _, _ => 0
private theorem quintic_der (v:ℕ→ℝ)(i:ℕ)(hi:i<6)(x:ℝ):HasDerivAt (quinticJet v i) (quinticJet v (i+1) x) x:=by
  interval_cases i
  · convert ((((((hasDerivAt_const x (v 0)).add (((((hasDerivAt_id x).pow 1).const_mul (v 1))).div_const 1)).add (((((hasDerivAt_id x).pow 2).const_mul (v 2))).div_const 2)).add (((((hasDerivAt_id x).pow 3).const_mul (v 3))).div_const 6)).add (((((hasDerivAt_id x).pow 4).const_mul (v 4))).div_const 24)).add (((((hasDerivAt_id x).pow 5).const_mul (v 5))).div_const 120)) using 1 <;> simp [quinticJet] <;> ring
  · convert (((((hasDerivAt_const x (v 1)).add (((((hasDerivAt_id x).pow 1).const_mul (v 2))).div_const 1)).add (((((hasDerivAt_id x).pow 2).const_mul (v 3))).div_const 2)).add (((((hasDerivAt_id x).pow 3).const_mul (v 4))).div_const 6)).add (((((hasDerivAt_id x).pow 4).const_mul (v 5))).div_const 24)) using 1 <;> simp [quinticJet] <;> ring
  · convert ((((hasDerivAt_const x (v 2)).add (((((hasDerivAt_id x).pow 1).const_mul (v 3))).div_const 1)).add (((((hasDerivAt_id x).pow 2).const_mul (v 4))).div_const 2)).add (((((hasDerivAt_id x).pow 3).const_mul (v 5))).div_const 6)) using 1 <;> simp [quinticJet] <;> ring
  · convert (((hasDerivAt_const x (v 3)).add (((((hasDerivAt_id x).pow 1).const_mul (v 4))).div_const 1)).add (((((hasDerivAt_id x).pow 2).const_mul (v 5))).div_const 2)) using 1 <;> simp [quinticJet] <;> ring
  · convert ((hasDerivAt_const x (v 4)).add (((((hasDerivAt_id x).pow 1).const_mul (v 5))).div_const 1)) using 1 <;> simp [quinticJet] <;> ring
  · convert (hasDerivAt_const x (v 5)) using 1 <;> simp [quinticJet] <;> ring

/-- After removing the matched quadratic Taylor polynomial, reflection
eliminates the odd coefficients, leaving the fourth coefficient with the
sixth derivative as the only remainder charge. -/
theorem first_defect_taylor (D:ℕ→ℝ→ℝ)
    (der:∀i<6,∀x∈RowBox,HasDerivAt (D i) (D (i+1) x) x)
    (c3:D 3 0=0)(c5:D 5 0=0){A:ℝ}(ap:0≤A)(bound:∀s∈RowBox,|D 6 s|≤A):
    |D 0 1-(D 0 0+D 1 0+D 2 0/2)-D 4 0/24|≤A:=by
  let E:=fun i x=>D i x-quinticJet (fun j=>D j 0) i x
  have zero:(0:ℝ)∈RowBox:=⟨le_rfl,zero_le_one⟩
  have control(i:ℕ)(hi:i<6)(next:∀s∈RowBox,|E (i+1) s|≤A):∀x∈RowBox,|E i x|≤A:=by
    intro x hx
    have d(s:ℝ)(hs:s∈RowBox):HasDerivAt (E i) (E (i+1) s) s:=(der i hi s hs).sub (quintic_der _ i hi s)
    have z:E i 0=0:=by interval_cases i <;> simp [E,quinticJet]
    have r:=(convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (fun y hy=>(d y hy).hasDerivWithinAt) next zero hx
    rw [z,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx.1] at r
    exact r.trans (mul_le_of_le_one_right ap hx.2)
  have top:∀s∈RowBox,|E 6 s|≤A:=by simpa [E,quinticJet] using bound
  have h:=control 0 (by decide) (control 1 (by decide) (control 2 (by decide) (control 3 (by decide) (control 4 (by decide) (control 5 (by decide) top))))) 1 ⟨zero_le_one,le_rfl⟩
  simpa [E,quinticJet,c3,c5,sub_sub] using h
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.first_defect_taylor
