import PhysicalThreeJet
open Real Set Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCalibration

private theorem increment {f g:ℝ→ℝ}{A x:ℝ}(ap:0≤A)(hx:x∈RowBox)
    (der:∀s∈RowBox,HasDerivAt f (g s) s)(bd:∀s∈RowBox,|g s|≤A):|f x-f 0|≤A:=by
  have h:=(convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy=>(der y hy).hasDerivWithinAt) bd (show (0:ℝ)∈RowBox from ⟨le_rfl,zero_le_one⟩) hx
  simp only [sub_zero,Real.norm_eq_abs,abs_of_nonneg hx.1] at h
  exact h.trans (mul_le_of_le_one_right ap hx.2)

private def cubicJet : ℕ→ℝ→ℝ
  | 0, x=>x^3/6
  | 1, x=>x^2/2
  | 2, x=>x
  | 3, _=>1
  | _, _=>0
private theorem cubic_der (i:ℕ)(hi:i<3)(x:ℝ):HasDerivAt (cubicJet i) (cubicJet (i+1) x) x:=by
  interval_cases i
  · convert (((hasDerivAt_id x).pow 3).div_const 6) using 1 <;> simp [cubicJet] <;> ring
  · convert (((hasDerivAt_id x).pow 2).div_const 2) using 1 <;> simp [cubicJet] <;> ring
  · exact hasDerivAt_id x

/-- Extract the leading degree-(3,3) term after subtracting the two
quadratic Taylor polynomials. The two degree-seven coefficients vanish for
the symmetric cube. The actual bound requires only (5,3), (4,4), (3,5). -/
theorem second_defect_taylor (D:JetTable3)(td:Differentiates3 D)
    (x0:D 4 3 0 0 0 0=0)(y0:D 3 4 0 0 0 0=0){A B C:ℝ}(ap:0≤A)(bp:0≤B)(cp:0≤C)
    (d53:∀x∈RowBox,∀y∈RowBox,|D 5 3 0 x y 0|≤A)
    (d44:∀x∈RowBox,∀y∈RowBox,|D 4 4 0 x y 0|≤B)
    (d35:∀x∈RowBox,∀y∈RowBox,|D 3 5 0 x y 0|≤C):
    |tensorRem (fun i j s t=>D i j 0 s t 0)-D 3 3 0 0 0 0/36|≤A+B+C:=by
  let Z:=D 3 3 0 0 0 0
  let T:=fun (i j:ℕ) (s t:ℝ)=>D i j 0 s t 0-Z*cubicJet i s*cubicJet j t
  have zero:(0:ℝ)∈RowBox:=⟨le_rfl,zero_le_one⟩
  have d43(x:ℝ)(hx:x∈RowBox)(y:ℝ)(hy:y∈RowBox):|D 4 3 0 x y 0|≤A+B:=by
    have ex:=increment ap hx (fun s hs=>td.x 4 3 0 (by decide) s hs y hy 0 zero) (fun s hs=>d53 s hs y hy)
    have ey:=increment bp hy (fun s hs=>td.y 4 3 0 (by decide) 0 zero s hs 0 zero) (d44 0 zero)
    rw [x0,sub_zero] at ey
    have h:=abs_sub_le (D 4 3 0 x y 0) (D 4 3 0 0 y 0) 0
    simp only [sub_zero] at h
    exact h.trans (add_le_add ex ey)
  have d34(y:ℝ)(hy:y∈RowBox):|D 3 4 0 0 y 0|≤C:=by
    have h:=increment cp hy (fun s hs=>td.y 3 4 0 (by decide) 0 zero s hs 0 zero) (d35 0 zero)
    simpa only [y0,sub_zero] using h
  have ma(x:ℝ)(hx:x∈RowBox)(y:ℝ)(hy:y∈RowBox):|T 3 3 x y|≤A+B+C:=by
    have ex:=increment (add_nonneg ap bp) hx (fun s hs=>td.x 3 3 0 (by decide) s hs y hy 0 zero) (fun s hs=>d43 s hs y hy)
    have ey:=increment cp hy (fun s hs=>td.y 3 3 0 (by decide) 0 zero s hs 0 zero) d34
    simpa only [T,cubicJet,mul_one,Z] using (abs_sub_le (D 3 3 0 x y 0) (D 3 3 0 0 y 0) Z).trans (add_le_add ex ey)
  have applyT:=tensor_taylor T (add_nonneg (add_nonneg ap bp) cp)
    (fun i hi j hj t ht s hs=>(td.x i j 0 (by omega) t ht s hs 0 zero).sub (((cubic_der i hi t).const_mul Z).mul_const (cubicJet j s)))
    (fun j hj t ht s hs=>(td.y 3 j 0 (by omega) t ht s hs 0 zero).sub ((cubic_der j hj s).const_mul (Z*cubicJet 3 t))) ma
  convert applyT using 2
  simp [tensorRem,yRem,T,cubicJet,Z];ring
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.second_defect_taylor
