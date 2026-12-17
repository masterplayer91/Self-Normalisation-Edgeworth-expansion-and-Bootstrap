import ShapeIntegral
open MeasureTheory Real Set Filter
open scoped ContDiff Topology NNReal
noncomputable section
namespace SelfNormalized.ShapeInverse
open RowCoverage
variable {E S F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def partialMap (q:E×S→F)(u:E×S):S→L[ℝ]F:=fderiv ℝ (fun t=>q (u.1,t)) u.2
theorem partial_smooth {r:ℕ}(q:E×S→F)(hq:ContDiff ℝ (r+1:ℕ) q):ContDiff ℝ r (partialMap q):=by
  let f:=fun (x:E×S) (t:S)=>q (x.1,t)
  have fC:ContDiff ℝ (r+1:ℕ) (Function.uncurry f):=hq.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact fC.fderiv contDiff_snd (by simp)

/-- Constructs the lift smoothness object used by the Lindeberg proof
from the integral on the fixed orthant. Its jets are genuine differentiated
integrals. Joint regularity yields measurability of every such jet. -/
theorem integral_lift {p:ℕ} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ:Measure E) [μ.IsAddHaarMeasure](D:Set E)(k:ℕ)(kd:Module.finrank ℝ E<k)
    (q:E×RowCoverage.Mark p→ℝ)(hq:ContDiff ℝ 3 q)(T:RowCoverage.Mark p→E)(tl:LipschitzWith 1 T)
    (C:ℝ)(C0:0≤C)(bounds:∀z s (j:ℕ),j≤3 → ‖iteratedFDeriv ℝ j (fun t=>q (z,t)) s‖≤C*decay k (z-T s))
    (origin:|∫z in D,q (z,0) ∂μ|≤1):
    ∃H:RowCoverage.LiftSmooth p (C*∫z,decay k z ∂μ),∀s,H.f s=∫z in D,q (z,s) ∂μ:=by
  let q₁:=partialMap q
  let q₂:=partialMap q₁
  let q₃:=partialMap q₂
  have r1:ContDiff ℝ 2 q₁:=partial_smooth q hq
  have r2:ContDiff ℝ 1 q₂:=partial_smooth q₁ r1
  have r3:ContDiff ℝ 0 q₃:=partial_smooth q₂ r2
  have m0(s):AEStronglyMeasurable (fun z:E=>q (z,s)) (μ.restrict D):=(hq.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have m1(s):AEStronglyMeasurable (fun z:E=>q₁ (z,s)) (μ.restrict D):=(r1.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have m2(s):AEStronglyMeasurable (fun z:E=>q₂ (z,s)) (μ.restrict D):=(r2.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have m3(s):AEStronglyMeasurable (fun z:E=>q₃ (z,s)) (μ.restrict D):=(r3.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have a0(s z):‖q (z,s)‖≤C*decay k (z-T s):=by simpa only [norm_iteratedFDeriv_zero] using bounds z s 0 (by decide)
  have a1(s z):‖q₁ (z,s)‖≤C*decay k (z-T s):=by
    have h:=bounds z s 1 (by decide)
    rw [←norm_iteratedFDeriv_fderiv (n:=0),norm_iteratedFDeriv_zero] at h
    exact h
  have a2(s z):‖q₂ (z,s)‖≤C*decay k (z-T s):=by
    have h:=bounds z s 2 (by decide)
    rw [←norm_iteratedFDeriv_fderiv (n:=1),←norm_iteratedFDeriv_fderiv (n:=0),norm_iteratedFDeriv_zero] at h
    exact h
  have a3(s z):‖q₃ (z,s)‖≤C*decay k (z-T s):=by
    have h:=bounds z s 3 (by decide)
    rw [←norm_iteratedFDeriv_fderiv (n:=2),←norm_iteratedFDeriv_fderiv (n:=1),←norm_iteratedFDeriv_fderiv (n:=0),norm_iteratedFDeriv_zero] at h
    exact h
  have d0(s)(z:E):HasFDerivAt (fun t=>q (z,t)) (q₁ (z,s)) s:=(hq.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) s |>.hasFDerivAt
  have d1(s)(z:E):HasFDerivAt (fun t=>q₁ (z,t)) (q₂ (z,s)) s:=(r1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) s |>.hasFDerivAt
  have d2(s)(z:E):HasFDerivAt (fun t=>q₂ (z,t)) (q₃ (z,s)) s:=(r2.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) s |>.hasFDerivAt
  have v0:=weighted_integral_step μ D k kd T tl (fun s z=>q (z,s)) (fun s z=>q₁ (z,s)) m0 m1 d0 C a0 a1 C0
  have v1:=weighted_integral_step μ D k kd T tl (fun s z=>q₁ (z,s)) (fun s z=>q₂ (z,s)) m1 m2 d1 C a1 a2 C0
  have v2:=weighted_integral_step μ D k kd T tl (fun s z=>q₂ (z,s)) (fun s z=>q₃ (z,s)) m2 m3 d2 C a2 a3 C0
  exact ⟨⟨_,_,_,_,fun s=>(v0 s).1,fun s=>(v1 s).1,fun s=>(v2 s).1,fun s=>(v2 s).2,(v0 0).2,(v1 0).2,origin⟩,fun s=>rfl⟩
end SelfNormalized.ShapeInverse
