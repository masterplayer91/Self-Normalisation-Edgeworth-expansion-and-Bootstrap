import SampleRelative
section
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.CutProjection
open SelfNormalized.Specification SelfNormalized.ProjectionDisk SelfNormalized.Experiments

def capCost := 1+4*π*(exp 1+1+6*exp 1)
def capFactor (θ:ℂ) (q:ℝ) :=
  let L:=exp (|θ.re| *q)
  let U:=‖θ‖*q
  1+4*π*(L+1+L*(U^2+U))

private theorem factor_le (θ:ℂ) {q u:ℝ} (hq:0≤q) (hu:1≤u)
    (hr:|θ.re| *q≤1) (h: (‖θ‖*q)^2+‖θ‖*q ≤ 6*u) :
    capFactor θ q ≤capCost*u := by
  let L:=exp (|θ.re| *q)
  have eL : L≤exp 1:=exp_le_exp.mpr hr
  have nn : 0≤(‖θ‖*q)^2+‖θ‖*q :=by positivity
  have e :=mul_le_mul eL h nn (exp_pos 1).le
  have y:=add_le_add (add_le_add_right eL 1) e
  have h0 : 0 ≤ 4*π := by positivity
  have m:=mul_le_mul_of_nonneg_left y h0
  have pos : 0≤1+4*π*(exp 1+1) := by positivity
  have y':= mul_le_mul_of_nonneg_left hu pos
  unfold capCost capFactor
  dsimp only at *
  nlinarith only [m,y']

/-- A constant to the kth power in the comparison disk, times at most
(1+energy)^k outside the disk. The exponential factor sees only real tilt. -/
theorem cap_product_gain {k} (a ξ t:Vec k) {q D:ℝ} (hq:0≤q)
    (realTilt:∀i,|a i| *|t i| *q ≤ 1) (scale:∀i,|t i| *q≤1)
    (inside:∀i,|t i| *q*D≤1) (hD:0≤D) :
    let θ:= fun i=> -contour a ξ i*(t i:ℂ)
    let E:=∑j,(ξ j)^2
    ((E≤D^2 → (∏i,capFactor (θ i) q)≤capCost^k) ∧
      (∏i,capFactor (θ i) q) ≤ capCost^k*(1+E)^k) := by
  intro θ E
  have coord (i:Fin k): (ξ i)^2≤E := Finset.single_le_sum (f:=fun j:Fin k=>(ξ j)^2)
    (fun _ _=>sq_nonneg _) (Finset.mem_univ _)
  have non:0≤E := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have rt (i:Fin k):|(θ i).re| *q≤1 := by
    simpa [θ,contour,Complex.mul_re,Complex.add_re,Complex.mul_im,abs_mul,Complex.ofReal_re,Complex.ofReal_im] using realTilt i
  have bn (i:Fin k): ‖θ i‖*q≤1+|t i| *q*|ξ i| := by
    have uu: ‖contour a ξ i‖≤|a i|+|ξ i|:=by
      apply (norm_add_le ..).trans_eq;simp
    have m:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right uu (abs_nonneg (t i))) hq
    simp only [θ,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    nlinarith only [m,realTilt i]
  have prodB (u:ℝ) (hu:1≤u) (hb:∀i,(‖θ i‖*q)^2+‖θ i‖*q≤6*u) :
      (∏i,capFactor (θ i) q)≤(capCost*u)^k := by
    have n (i:Fin k) : 0≤capFactor (θ i) q := by unfold capFactor;positivity
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (Finset.prod_le_prod (s:=Finset.univ) (fun i _=>n i) (fun i _=>factor_le _ hq hu (rt i) (hb i)))
  refine ⟨fun h=>?_,?_⟩
  · have est:=prodB 1 le_rfl (fun i=>by
      have ac:=abs_le_of_sq_le_sq ((coord i).trans h) hD
      have mc:=mul_le_mul_of_nonneg_left ac (mul_nonneg (abs_nonneg (t i)) hq)
      have z:‖θ i‖*q≤2:=by linarith [bn i,inside i]
      have nz:0≤‖θ i‖*q:=by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr z) (by linarith:0≤2+‖θ i‖*q)])
    simpa using est
  · have est:=prodB (1+E) (by linarith) (fun i=>by
      have z:‖θ i‖*q ≤ 1+|ξ i| :=
        (bn i).trans (add_le_add_left (by simpa using mul_le_mul_of_nonneg_right (scale i) (abs_nonneg (ξ i))) _)
      have z2 := sq_le_sq₀ (by positivity : 0≤‖θ i‖*q) (by positivity : 0≤1+|ξ i|)
      have v:= z2.mpr z
      have r:=sq_abs (ξ i)
      nlinarith [v,coord i,sq_nonneg (|ξ i|-1)])
    simpa [mul_pow] using est
end SelfNormalized.CutProjection
end
end
