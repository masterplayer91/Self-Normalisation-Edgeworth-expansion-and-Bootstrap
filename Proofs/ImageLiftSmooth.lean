import ActualLiftSmooth
import Mathlib.MeasureTheory.Function.Jacobian
open MeasureTheory Real Set Finset
open scoped ContDiff Topology NNReal
noncomputable section
namespace SelfNormalized.ShapeInverse
open RowCoverage
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- The exact probability of the image of a fixed orthant by a smooth
fitted chart yields the C³ proxy for row replacement. No derivative of
this probability is assumed. Spatial density derivatives and ordinary
bounds of the chart/Jacobian are the primitive analytic inputs. -/
theorem image_lift {p k:ℕ}(μ:Measure E) [μ.IsAddHaarMeasure](D:Set E)(dm:MeasurableSet D)
    (kd:Module.finrank ℝ E<k)(g:E→ℝ)(gd:ContDiff ℝ 3 g)
    (gp:∀z,0≤g z)(ig:Integrable g μ)(prob:(∫z,g z ∂μ)≤1)
    (Φ:E×Mark p→E)(fd:ContDiff ℝ 3 Φ)(J:E×Mark p→ℝ)(jd:ContDiff ℝ 3 J)
    (spatial:∀s,InjOn (fun z=>Φ (z,s)) D)
    (det:∀z s,J (z,s)=|(fderiv ℝ (fun x=>Φ (x,s)) z).det|)
    (T:Mark p→E)(tl:LipschitzWith 1 T)
    (B C L N:ℝ)(Bp:0≤B)(Cp:0≤C)(Lp:0≤L)(Np:0≤N)
    (dis:∀z s,‖(z-T s)-Φ (z,s)‖≤B)
    (gb:∀z (i:ℕ),i≤3 → ‖iteratedFDeriv ℝ i g z‖≤C*decay k z)
    (fb:∀z s (i:ℕ), 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i (fun t=>Φ (z,t)) s‖≤L^i)
    (jb:∀z s (i:ℕ),i≤3 → ‖iteratedFDeriv ℝ i (fun t=>J (z,t)) s‖≤N):
    let terms:=fun j:ℕ=>∑i∈range (j+1),(j.choose i:ℝ)*N*((j-i).factorial:ℝ)*(C*L^(j-i)*(1+B)^k)
    let K:=(∑j∈range 4,terms j)*∫z,decay k z ∂μ
    ∃H:LiftSmooth p K,∀s,H.f s=∫z in (fun x=>Φ (x,s)) '' D,g z ∂μ:=by
  intro terms K
  let q:=fun x:E×Mark p=>J x*g (Φ x)
  have qd:ContDiff ℝ 3 q:=jd.mul (gd.comp fd)
  let U:=∑j∈range 4,terms j
  have tn(j:ℕ):0≤terms j:=Finset.sum_nonneg (fun _ _=>by positivity)
  have U0:0≤U:=Finset.sum_nonneg (fun j _=>tn j)
  have qbd(z:E)(s:Mark p)(j:ℕ)(hs:j≤3):‖iteratedFDeriv ℝ j (fun t=>q (z,t)) s‖≤U*decay k (z-T s):=by
    have b:=pullback_decay hs g (fun t=>Φ (z,t)) (fun t=>J (z,t)) gd (fd.comp (contDiff_const.prodMk contDiff_id))
      (jd.comp (contDiff_const.prodMk contDiff_id)) s (z-T s) B C L N Bp Cp Lp Np (dis z s)
      (gb (Φ (z,s))) (fb z s) (jb z s)
    exact b.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _=>tn i) (Finset.mem_range.mpr (by omega : j<4))) (decay_pos k _).le)
  have cv(s:Mark p):(∫z in (fun x=>Φ (x,s)) '' D,g z ∂μ)=∫z in D,q (z,s) ∂μ:=by
    have dr:∀z,HasFDerivAt (fun x=>Φ (x,s)) (fderiv ℝ (fun x=>Φ (x,s)) z) z:=
      fun z=>(fd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) z |>.hasFDerivAt
    simpa only [q,det,smul_eq_mul] using integral_image_eq_integral_abs_det_fderiv_smul μ dm
      (fun z _=>(dr z).hasFDerivWithinAt) (spatial s) g
  have origin:|∫z in D,q (z,0) ∂μ|≤1:=by
    rw [←cv,abs_of_nonneg (integral_nonneg gp)]
    exact (integral_mono_measure Measure.restrict_le_self (ae_of_all _ gp) ig).trans prob
  obtain ⟨H,h⟩:=integral_lift μ D k kd q qd T tl U U0 qbd origin
  exact ⟨H,fun s=>(h s).trans (cv s).symm⟩
end SelfNormalized.ShapeInverse
