import TensorTaylor
import ThirdDefectParity
open Real Set
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
open RowCoverage

abbrev RowBox := Icc (0:ℝ) 1
abbrev JetTable3 := ℕ→ℕ→ℕ→ℝ→ℝ→ℝ→ℝ

def thirdVariableRem (D:JetTable3) (i j:ℕ) (x y:ℝ):ℝ:=
   D i j 0 x y 1-(D i j 0 x y 0+D i j 1 x y 0+D i j 2 x y 0/2)
/-- Product of three Taylor-remainder operators, one per retained row. -/
def threeRem (D:JetTable3):ℝ:= tensorRem (thirdVariableRem D)

/-- Derivative conventions for a trivariate jet table up to total degree ten.
The box keeps the three independent row magnitudes separate. -/
structure Differentiates3 (D:JetTable3):Prop where
  x:∀ i j k, i+j+k<10→∀s∈RowBox,∀t∈RowBox,∀u∈RowBox,
      HasDerivAt (fun x=>D i j k x t u) (D (i+1) j k s t u) s
  y:∀ i j k, i+j+k<10→∀s∈RowBox,∀t∈RowBox,∀u∈RowBox,
      HasDerivAt (fun y=>D i j k s y u) (D i (j+1) k s t u) t
  z:∀ i j k, i+j+k<10→∀s∈RowBox,∀t∈RowBox,∀u∈RowBox,
      HasDerivAt (D i j k s t) (D i j (k+1) s t u) u

private theorem vary {f f':ℝ→ℝ}{c t:ℝ}(cp:0≤c)(t₁:t∈RowBox)
    (d:∀s∈RowBox,HasDerivAt f (f' s) s)(bd:∀s∈RowBox,|f' s|≤c):
    |f t-f 0|≤c:=by
  have r:=(convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx=>(d x hx).hasDerivWithinAt)
    (fun x hx=>by simpa only [Real.norm_eq_abs] using bd x hx)
    (show (0:ℝ)∈RowBox from ⟨le_rfl,zero_le_one⟩) t₁
  simp only [sub_zero,Real.norm_eq_abs,abs_of_nonneg t₁.1] at r
  exact r.trans (mul_le_of_le_one_right cp t₁.2)

/-- The cubic Taylor remainder of each of three independently perturbed rows.
Parity removes the (3,3,3) origin jet. Only the permutations of (4,3,3)
occur on the right, as required by the sixth-moment interpolation. -/
theorem three_defect_taylor (D:JetTable3)(der:Differentiates3 D)
    (atZero:D 3 3 3 0 0 0=0) {A B C:ℝ} (ap:0≤A)(bp:0≤B)(cp:0≤C)
    (dx:∀x∈RowBox,∀y∈RowBox,∀z∈RowBox,|D 4 3 3 x y z|≤A)
    (dy:∀x∈RowBox,∀y∈RowBox,∀z∈RowBox,|D 3 4 3 x y z|≤B)
    (dz:∀x∈RowBox,∀y∈RowBox,∀z∈RowBox,|D 3 3 4 x y z|≤C):
    |threeRem D| ≤ A+B+C := by
  have z₀:(0:ℝ)∈RowBox:=⟨le_rfl,zero_le_one⟩
  have z₁:(1:ℝ)∈RowBox:=⟨zero_le_one,le_rfl⟩
  have mixed(x:ℝ)(hx:x∈RowBox)(y:ℝ)(hy:y∈RowBox)(z:ℝ)(hz:z∈RowBox): |D 3 3 3 x y z|≤A+B+C:=by
    have a:=vary ap hx (fun t ht=>der.x 3 3 3 (by decide) t ht y hy z hz) (fun t ht=>dx t ht y hy z hz)
    have b:=vary bp hy (fun t ht=>der.y 3 3 3 (by decide) 0 z₀ t ht z hz) (fun t ht=>dy 0 z₀ t ht z hz)
    have c:=vary cp hz (fun t ht=>der.z 3 3 3 (by decide) 0 z₀ 0 z₀ t ht) (fun t ht=>dz 0 z₀ 0 z₀ t ht)
    rw [atZero,sub_zero] at c
    have e:=abs_sub_le (D 3 3 3 x y z) (D 3 3 3 0 y z) (D 3 3 3 0 0 z)
    have f:=abs_sub_le (D 3 3 3 x y z) (D 3 3 3 0 0 z) 0
    rw [sub_zero,sub_zero] at f;linarith
  let H:=thirdVariableRem D
  have Dx(i:ℕ)(hi:i<3)(j:ℕ)(hj:j≤2)(x:ℝ)(hx:x∈RowBox)(y:ℝ)(hy:y∈RowBox):
      HasDerivAt (fun r=>H i j r y) (H (i+1) j x y) x :=
    (der.x i j 0 (by omega) x hx y hy 1 z₁).sub (((der.x i j 0 (by omega) x hx y hy 0 z₀).add
       (der.x i j 1 (by omega) x hx y hy 0 z₀)).add ((der.x i j 2 (by omega) x hx y hy 0 z₀).div_const 2))
  have Dy(j:ℕ)(hj:j<3)(x:ℝ)(hx:x∈RowBox)(y:ℝ)(hy:y∈RowBox):
      HasDerivAt (H 3 j x) (H 3 (j+1) x y) y :=
    (der.y 3 j 0 (by omega) x hx y hy 1 z₁).sub (((der.y 3 j 0 (by omega) x hx y hy 0 z₀).add
       (der.y 3 j 1 (by omega) x hx y hy 0 z₀)).add ((der.y 3 j 2 (by omega) x hx y hy 0 z₀).div_const 2))
  apply tensor_taylor H (by positivity) Dx Dy
  intro t ht s hs
  have h:=directional_remainder (D 3 3 0 t s) (D 3 3 1 t s) (D 3 3 2 t s) (D 3 3 3 t s)
     (A+B+C) 0 _ (by positivity) (der.z 3 3 0 (by decide) t ht s hs) (der.z 3 3 1 (by decide) t ht s hs)
     (der.z 3 3 2 (by decide) t ht s hs) (mixed t ht s hs) (show |D 3 3 0 t s 1-D 3 3 0 t s 1|≤0 by simp)
  simpa only [H,thirdVariableRem,zero_add] using h
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.three_defect_taylor
