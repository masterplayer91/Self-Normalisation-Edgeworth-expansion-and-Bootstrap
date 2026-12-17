import SignedRowDerivatives
open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
namespace SelfNormalized.CubeTensorMoments
abbrev RowPlane:=ℝ×ℝ
def partialY (j:ℕ)(f:RowPlane→ℝ)(w:RowPlane):ℝ:=iteratedDeriv j (fun y=>f (w.1,y)) w.2

theorem partialY_smooth (j k:ℕ){f:RowPlane→ℝ}(sf:ContDiff ℝ (j+k:ℕ) f):ContDiff ℝ k (partialY j f):=by
  induction j generalizing k with
  | zero =>simpa [partialY] using sf
  | succ j ih =>
    have s:ContDiff ℝ (k+1:ℕ) (partialY j f):=ih (k+1) (by simpa only [Nat.succ_add,Nat.add_succ] using sf)
    have eq:partialY (j+1) f=fun w=>(fderiv ℝ (partialY j f) w) (0,1):=by
      funext w
      have line:HasDerivAt (fun t:ℝ=>(w.1,t)) (0,1) w.2:=(hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      have d:=(s.differentiable (by simp) w).hasFDerivAt.comp_hasDerivAt w.2 line
      unfold partialY;rw [iteratedDeriv_succ]
      exact d.deriv
    rw [eq];exact (s.fderiv_right (by simp)).clm_apply contDiff_const

def rowCoefficient (i j:ℕ)(f:RowPlane→ℝ):ℝ:=
  iteratedDeriv i (fun x=>partialY j f (x,0)) 0 / ((i.factorial:ℝ)*(j.factorial:ℝ))

theorem coefficient_congr {f g:RowPlane→ℝ}(i j:ℕ)(eq:f=ᶠ[𝓝 0]g):rowCoefficient i j f=rowCoefficient i j g:=by
  have tr:Tendsto (fun x:ℝ=>(x,(0:ℝ))) (𝓝 0) (𝓝 (0:RowPlane)):=(continuous_id.prodMk continuous_const).continuousAt.tendsto
  have e:(fun x:ℝ=>partialY j f (x,0))=ᶠ[𝓝 0](fun x=>partialY j g (x,0)):=by
    filter_upwards [tr.eventually eq.eventually_nhds] with x h
    have line:Tendsto (fun y:ℝ=>(x,y)) (𝓝 0) (𝓝 (x,0)):=(continuous_const.prodMk continuous_id).continuousAt.tendsto
    have he:(fun y:ℝ=>f (x,y))=ᶠ[𝓝 0](fun y=>g (x,y)):=line.eventually h
    exact he.iteratedDeriv_eq j
  unfold rowCoefficient;rw [e.iteratedDeriv_eq i]

def rowMonomial (m n:ℕ)(f:RowPlane→ℝ)(w:RowPlane):ℝ:=w.1^m*w.2^n*f w

private theorem slide {i j m n:ℕ}(f:RowPlane→ℝ)(sf:ContDiff ℝ (i+j:ℕ) f)(le:j≤n)(x:ℝ):
    partialY j (rowMonomial m n f) (x,0) =
      if j=n then x^m*((j.factorial:ℝ)*f (x,0)) else 0:=by
  have sj:ContDiff ℝ j (fun y=>f (x,y)):= (sf.of_le (by exact_mod_cast (show j≤ i+j by omega))).comp (contDiff_const.prodMk contDiff_id)
  have sh:ContDiffAt ℝ j (fun y=>y^n*f (x,y)) 0:=((contDiff_id.pow n).mul sj).contDiffAt
  unfold partialY rowMonomial
  simp only [mul_assoc]
  rw [iteratedDeriv_const_mul sh,physical_shift j n sj le]
  split <;> simp_all

/-- The (i,j) coefficient of a marked monomial, including the cases in
which one row has already used more physical degree than available. -/
theorem shifted_row_coefficient {i j m n:ℕ}(f:RowPlane→ℝ)(sf:ContDiff ℝ (i+j:ℕ) f)(le:j≤n)(lx:i≤m):
    rowCoefficient i j (rowMonomial m n f)=if i=m ∧ j=n then f (0,0) else 0:=by
  unfold rowCoefficient
  simp_rw [slide f sf le]
  by_cases hn:j=n
  · simp only [hn,if_true,and_true]
    have sx:ContDiff ℝ i (fun x=> (n.factorial:ℝ)*f (x,0)):=
      contDiff_const.mul ((sf.of_le (by exact_mod_cast (show i≤ i+j by omega))).comp (contDiff_id.prodMk contDiff_const))
    rw [physical_shift i m sx lx]
    split <;> simp_all [mul_assoc]
    field_simp;ring
  · have z:iteratedDeriv i (fun _:ℝ=> (0:ℝ)) 0=0:=by rw [iteratedDeriv_eq_iteratedFDeriv,iteratedFDeriv_zero_fun];rfl
    simp [hn,z]

/-- A surplus of x-degree kills the coefficient regardless of the y degree. -/
theorem x_surplus {i j m:ℕ}(f:RowPlane→ℝ)(sf:ContDiff ℝ (i+j:ℕ) f)(lx:i<m):
    rowCoefficient i j (fun w=>w.1^m*f w)=0:=by
  have sj(x:ℝ):ContDiffAt ℝ j (fun y=>f (x,y)) 0:=((sf.of_le (by exact_mod_cast (show j≤ i+j by omega))).comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have eq:(fun x:ℝ=>partialY j (fun w=>w.1^m*f w) (x,0))=fun x=>x^m*partialY j f (x,0):=by
    funext x;unfold partialY;dsimp only;exact iteratedDeriv_const_mul (sj x) (x^m)
  have sx:ContDiff ℝ i (fun x=>partialY j f (x,0)):=(partialY_smooth j i (by simpa only [Nat.add_comm j i] using sf)).comp (contDiff_id.prodMk contDiff_const)
  unfold rowCoefficient;rw [eq,physical_shift i m sx lx.le,if_neg lx.ne,zero_div]
theorem y_surplus {i j n:ℕ}(f:RowPlane→ℝ)(sf:ContDiff ℝ (i+j:ℕ) f)(ly:j<n):
    rowCoefficient i j (fun w=>w.2^n*f w)=0:=by
  have eq:(fun x:ℝ=>partialY j (fun w=>w.2^n*f w) (x,0))=fun _=>0:=by
    funext x;unfold partialY;dsimp only
    have sj:ContDiff ℝ j (fun y=>f (x,y)) :=
      (sf.of_le (by exact_mod_cast (show j ≤ i+j by omega))).comp (contDiff_const.prodMk contDiff_id)
    rw [physical_shift j n sj ly.le,if_neg ly.ne]
  unfold rowCoefficient;rw [eq,iteratedDeriv_eq_iteratedFDeriv,iteratedFDeriv_zero_fun];simp

theorem coefficient_add (i j:ℕ){f g:RowPlane→ℝ} (sf:ContDiff ℝ (i+j:ℕ) f)(sg:ContDiff ℝ (i+j:ℕ) g):
    rowCoefficient i j (f+g)=rowCoefficient i j f+rowCoefficient i j g:=by
  have d(q:RowPlane→ℝ)(sm:ContDiff ℝ (i+j:ℕ) q)(x:ℝ):ContDiffAt ℝ j (fun y=>q (x,y)) 0:=
    ((sm.of_le (by exact_mod_cast (show j ≤ i+j by omega))).comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have sx(q:RowPlane→ℝ)(sm:ContDiff ℝ (i+j:ℕ) q):ContDiffAt ℝ i (fun x=>partialY j q (x,0)) 0:=
    ((partialY_smooth j i (by simpa only [Nat.add_comm j i] using sm)).comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have eq:(fun x:ℝ=>partialY j (f+g) (x,0))=(fun x=>partialY j f (x,0))+(fun x=>partialY j g (x,0)):=by
    funext x;exact iteratedDeriv_add (d f sf x) (d g sg x)
  unfold rowCoefficient;rw [eq,iteratedDeriv_add (sx f sf) (sx g sg),add_div]
end SelfNormalized.CubeTensorMoments
#print axioms SelfNormalized.CubeTensorMoments.x_surplus
