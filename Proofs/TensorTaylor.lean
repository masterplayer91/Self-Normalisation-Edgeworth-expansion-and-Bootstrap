import Self_Normalized_Bootstrap
open Set Real
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
open RowCoverage

/-- The residual after removing the constant, linear and quadratic terms
in the second row variable. D i j gives the two successive derivatives. -/
def yRem (D:ℕ→ℕ→ℝ→ℝ→ℝ) (i:ℕ)(t:ℝ):ℝ :=
  D i 0 t 1-(D i 0 t 0 + D i 1 t 0 + D i 2 t 0/2)

def tensorRem (D:ℕ→ℕ→ℝ→ℝ→ℝ):ℝ :=
  yRem D 0 1-(yRem D 0 0+yRem D 1 0+yRem D 2 0/2)

/-- A mixed six-derivative bound for two weighted row perturbations.
Only a (3,3) derivative is used and the two row magnitudes can therefore
remain factors. This is a genuine second-order Taylor estimate at each row,
without differentiating a signed expectation. -/
theorem tensor_taylor (D:ℕ→ℕ→ℝ→ℝ→ℝ) {C:ℝ} (C0:0≤C)
    (dx:∀i<3,∀j≤2,∀t∈Icc (0:ℝ) 1,∀s∈Icc (0:ℝ) 1,
      HasDerivAt (fun r=>D i j r s) (D (i+1) j t s) t)
    (dy:∀j<3,∀t∈Icc (0:ℝ) 1,∀s∈Icc (0:ℝ) 1,
      HasDerivAt (D 3 j t) (D 3 (j+1) t s) s)
    (mixed:∀t∈Icc (0:ℝ) 1,∀s∈Icc (0:ℝ) 1,|D 3 3 t s|≤C):
    |tensorRem D|≤C := by
  have t0:(0:ℝ)∈Icc 0 1:=⟨le_rfl,zero_le_one⟩
  have t1:(1:ℝ)∈Icc 0 1:=⟨zero_le_one,le_rfl⟩
  have dre(i:ℕ)(hi:i<3)(t:ℝ)(ht:t∈Icc 0 1):HasDerivAt (yRem D i) (yRem D (i+1) t) t :=
    (dx i hi 0 (by decide) t ht 1 t1).sub
     (((dx i hi 0 (by decide) t ht 0 t0).add (dx i hi 1 (by decide) t ht 0 t0)).add
       ((dx i hi 2 (by decide) t ht 0 t0).div_const 2))
  have bd(t:ℝ)(ht:t∈Icc 0 1): |yRem D 3 t|≤C:=by
    have bound:=directional_remainder (D 3 0 t) (D 3 1 t) (D 3 2 t) (D 3 3 t) C 0 _ C0
      (dy 0 (by decide) t ht) (dy 1 (by decide) t ht) (dy 2 (by decide) t ht) (mixed t ht)
      (show |D 3 0 t 1-D 3 0 t 1|≤0 by simp)
    simpa [yRem] using bound
  simpa only [tensorRem,zero_add] using directional_remainder (yRem D 0) (yRem D 1) (yRem D 2)
    (yRem D 3) C 0 (yRem D 0 1) C0 (dre 0 (by decide)) (dre 1 (by decide)) (dre 2 (by decide)) bd (by simp)
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.tensor_taylor
