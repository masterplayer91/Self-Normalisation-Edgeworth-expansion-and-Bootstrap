import AllOrderIntegral
import Mathlib.MeasureTheory.Function.Jacobian
open MeasureTheory Real Set Finset
open scoped ContDiff Topology NNReal
noncomputable section
namespace SelfNormalized.ShapeInverse
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

variable {S:Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
/-- The fitted image probability is C^r, with an explicit bound for every derivative through r, including r=12. This assertion uses no smooth probability-law hypothesis. -/
theorem all_order_image {k r:ℕ}(rp:1≤r)(μ:Measure E) [μ.IsAddHaarMeasure](D:Set E)(dm:MeasurableSet D)
    (kd:Module.finrank ℝ E<k)(g:E→ℝ)(gd:ContDiff ℝ r g)
    (gp:∀z,0≤g z)(ig:Integrable g μ)(prob:(∫z,g z ∂μ)≤1)
    (Φ:E×S→E)(fd:ContDiff ℝ r Φ)(J:E×S→ℝ)(jd:ContDiff ℝ r J)
    (spatial:∀s,InjOn (fun z=>Φ (z,s)) D)
    (det:∀z s,J (z,s)=|(fderiv ℝ (fun x=>Φ (x,s)) z).det|)
    (T:S→E)(tl:LipschitzWith 1 T)
    (B C L N:ℝ)(Bp:0≤B)(Cp:0≤C)(Lp:0≤L)(Np:0≤N)
    (dis:∀z s,‖(z-T s)-Φ (z,s)‖≤B)
    (gb:∀z (i:ℕ),i≤r → ‖iteratedFDeriv ℝ i g z‖≤C*decay k z)
    (fb:∀z s (i:ℕ), 1 ≤ i → i ≤ r → ‖iteratedFDeriv ℝ i (fun t=>Φ (z,t)) s‖≤L^i)
    (jb:∀z s (i:ℕ),i≤r → ‖iteratedFDeriv ℝ i (fun t=>J (z,t)) s‖≤N):
    let terms:=fun j:ℕ=>∑i∈range (j+1),(j.choose i:ℝ)*N*((j-i).factorial:ℝ)*(C*L^(j-i)*(1+B)^k)
    let K:=(∑j∈range (r+1),terms j)*∫z,decay k z ∂μ
    let H:=fun s=>∫z in (fun x=>Φ (x,s)) '' D,g z ∂μ
    (∀s,0≤H s ∧ H s≤1) ∧ ContDiff ℝ r H ∧ ∀s j,j≤r → ‖iteratedFDeriv ℝ j H s‖≤K:=by
  intro terms K H
  let q:=fun x:E×S=>J x*g (Φ x)
  have qd:ContDiff ℝ r q:=jd.mul (gd.comp fd)
  let U:=∑j∈range (r+1),terms j
  have tn(j:ℕ):0≤terms j:=Finset.sum_nonneg (fun _ _=>by positivity)
  have U0:0≤U:=Finset.sum_nonneg (fun j _=>tn j)
  have qbd(z:E)(s:S)(j:ℕ)(hs:j≤r):‖iteratedFDeriv ℝ j (fun t=>q (z,t)) s‖≤U*decay k (z-T s):=by
    have b:=pullback_decay hs g (fun t=>Φ (z,t)) (fun t=>J (z,t)) gd (fd.comp (contDiff_const.prodMk contDiff_id))
      (jd.comp (contDiff_const.prodMk contDiff_id)) s (z-T s) B C L N Bp Cp Lp Np (dis z s)
      (gb (Φ (z,s))) (fb z s) (jb z s)
    exact b.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _=>tn i) (Finset.mem_range.mpr (by omega : j<r+1))) (decay_pos k _).le)
  have cv(s:S):(∫z in (fun x=>Φ (x,s)) '' D,g z ∂μ)=∫z in D,q (z,s) ∂μ:=by
    have dr:∀z,HasFDerivAt (fun x=>Φ (x,s)) (fderiv ℝ (fun x=>Φ (x,s)) z) z:=
      fun z=>(fd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by exact_mod_cast rp) z |>.hasFDerivAt
    simpa only [q,det,smul_eq_mul] using integral_image_eq_integral_abs_det_fderiv_smul μ dm
      (fun z _=>(dr z).hasFDerivWithinAt) (spatial s) g
  have eqn:H=(fun s=>∫z in D,q (z,s) ∂μ):=funext cv
  have i:=all_order_integral μ D k kd T tl U U0 r q qd qbd
  refine ⟨fun s=>⟨integral_nonneg gp,(integral_mono_measure Measure.restrict_le_self (ae_of_all _ gp) ig).trans prob⟩,?_,?_⟩
  · rw [eqn];exact i.1
  · rw [eqn];exact i.2
end SelfNormalized.ShapeInverse
