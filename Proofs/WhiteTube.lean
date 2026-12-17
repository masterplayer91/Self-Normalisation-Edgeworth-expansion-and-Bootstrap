import PhysicalPoly
import LiteralProjection
noncomputable section
open Complex MeasureTheory Set Real
open scoped BigOperators Matrix NNReal
set_option maxHeartbeats 1000000
namespace SelfNormalized.CutProjection
open Specification Experiments ProjectionDisk OperatorCylinder ShiftedInversion GaussianSymbols RowCoefficient

def tubeConstant (C κ:ℝ):=C+8*(1+κ⁻¹)^2+4

theorem bil_white {k} (A R:Matrix (Fin k) (Fin k) ℝ) (fac:A*A.transpose=R) (x:Vec k) :
    GaussianOrthant.bil R x x=∑j,(whiteReal A x j)^2:=by
  have wa:whiteReal A x=x ᵥ* A:=rfl
  rw [wa];change (∑i,∑j,x i*(R i j*x j))=_
  simp only [←Finset.mul_sum]
  change dotProduct x (R.mulVec x)=_
  rw [←fac,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.mulVec_transpose]
  simp [dotProduct,sq]

theorem inverse_white_bound {k} (A L R:Matrix (Fin k) (Fin k) ℝ) (inv:L*A=1) (fac:A*A.transpose=R)
    {κ:ℝ} (hκ:0<κ) (lo:∀v:Vec k,κ*(∑i,(v i)^2)≤GaussianOrthant.bil R v v)
    (v:Vec k) (h:∀i,|v i|≤1):
    (∑i,((v ᵥ* L) i)^2)≤(k:ℝ)/κ:=by
  apply (le_div_iff₀ hκ).mpr
  have e:whiteReal A (v ᵥ* L)=v:=by change (v ᵥ* L) ᵥ* A=v; rw [Matrix.vecMul_vecMul,inv,Matrix.vecMul_one]
  have ld:=lo (v ᵥ* L);rw [bil_white A R fac,e] at ld
  rw [mul_comm]
  apply ld.trans
  calc _ ≤ ∑ _i:Fin k,(1:ℝ) := by
           apply Finset.sum_le_sum;intro i _
           have b:=abs_le.mp (h i)
           nlinarith only [mul_nonneg (sub_nonneg.mpr b.2) (show 0≤1+v i by linarith only [b.1])]
       _ = _ := by simp

theorem tube_tilt_budget {k:ℕ} (hk:0<k) {H w κ C:ℝ} (hH:0≤H) (w0:0≤w) (w1:w≤1) (hκ:0<κ) (C1:1≤C) :
    let r:=2*((κ⁻¹/κ)*((k:ℝ)*(H+w)^2)+(k:ℝ))
    let V:=(tubeConstant C κ*sqrt k*(1+H))^2
    r≤V ∧ 2*r+2≤V ∧ (k:ℝ)/κ≤V:=by
  intro r V
  have k1:1≤(k:ℝ):=by exact_mod_cast hk
  have inv0:0≤κ⁻¹:=(inv_pos.mpr hκ).le
  have x:0≤1+H:=by linarith
  have hsq:1≤(1+H)^2:=by nlinarith only [hH,sq_nonneg H]
  have W:(H+w)^2≤(1+H)^2:=pow_le_pow_left₀ (by linarith) (by linarith) _
  have ts:tubeConstant C κ≥4*(1+κ⁻¹):=by unfold tubeConstant;nlinarith only [C1,inv0,sq_nonneg κ⁻¹]
  have tc:0≤tubeConstant C κ:=by linarith only [ts,inv0]
  let b:=(k:ℝ)*(1+H)^2
  have kb:(k:ℝ)≤b:=by dsimp [b];simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg k)
  have b0:0≤b:=by positivity
  have vmax:V=tubeConstant C κ^2*b:=by dsimp [V,b];rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)];ring
  have rg:r≤2*(κ⁻¹)^2*b+2*b:=by
    have h:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left W (Nat.cast_nonneg k)) (sq_nonneg κ⁻¹)
    dsimp [r,b] at *
    rw [div_eq_mul_inv,←pow_two]
    linarith only [h,kb]
  have s2:(4*(1+κ⁻¹))^2≤tubeConstant C κ^2:=pow_le_pow_left₀ (by positivity) ts _
  have long:(4*κ⁻¹^2+6)*b≤V:=by
    rw [vmax];apply mul_le_mul_of_nonneg_right _ b0
    nlinarith only [s2,inv0,sq_nonneg κ⁻¹]
  have r0:0≤r:=by unfold r;positivity
  have r2:2*r+2≤V:=by nlinarith only [rg,long,kb,k1]
  have kv:(k:ℝ)/κ≤V:=by
    rw [div_eq_mul_inv]
    have cb:=mul_le_mul_of_nonneg_right kb inv0
    have cb2:κ⁻¹≤4*κ⁻¹^2+6:=by nlinarith only [sq_nonneg (κ⁻¹-1)]
    have b2:=mul_le_mul_of_nonneg_right cb2 b0
    nlinarith only [cb,b2,long]
  exact ⟨by linarith only [r0,r2],r2,kv⟩

theorem white_tube {k:ℕ} (hk:0<k) (A L R:Matrix (Fin k) (Fin k) ℝ) (inv:L*A=1) (ab:A*L=1) (fac:A*A.transpose=R)
    {κ H w C d P0 σ:ℝ} (hκ:0<κ) (hH:0≤H) (w0:0≤w) (w1:w≤1) (C1:1≤C) (d1:1≤d)
    (kd:(k:ℝ)/κ≤d^2) (lo:∀v:Vec k,κ*(∑i,(v i)^2)≤GaussianOrthant.bil R v v)
    (P:RealSourcePoly k)
    (bound:∀a ξ:Vec k,(∑i,(a i)^2)≤(tubeConstant C κ*sqrt k*(1+H))^2 → (∑i,(ξ i)^2)≤d^2 →
      ‖applySource (contour a ξ) P‖≤P0) :
    let sig:=fun z:Plane k=>applySource z (whitePoly L P)
    let r:=2*((κ⁻¹/κ)*((k:ℝ)*(H+w)^2)+(k:ℝ))
    (∀z:Plane k,(∀j,‖z j‖≤1) → ‖sig z‖≤P0) ∧
    ∀a:Vec k,(∑i,(a i)^2)≤r →
       (∀z:Vec k, energy σ z≤d^2 → ‖sig (whiteZ A a (σ⁻¹ • z))‖≤P0) ∧
       (∀v:Vec k,(∑i,(v i)^2)=1 → ∀w:ℂ,‖w‖=1 →
        ‖sig (fun j=>(whiteReal A a j:ℂ)+((whiteReal A v j:ℂ)*Complex.I)*w)‖≤P0) :=by
  intro sig r
  obtain ⟨hr,rot,kr⟩:=tube_tilt_budget hk hH w0 w1 hκ C1
  constructor
  · intro z hz
    let a:Vec k := (fun i=>(z i).re) ᵥ* L
    let v:Vec k := (fun i=>(z i).im) ᵥ* L
    have aa:=inverse_white_bound A L R inv fac hκ lo (fun i=>(z i).re) (fun i=>(Complex.abs_re_le_norm _).trans (hz i))
    have vv:=inverse_white_bound A L R inv fac hκ lo (fun i=>(z i).im) (fun i=>(Complex.abs_im_le_norm _).trans (hz i))
    have same:(fun j=>∑l,(L l j:ℂ)*z l)=contour a v:=by
      funext j;apply Complex.ext <;> simp [a,v,contour,Matrix.vecMul,dotProduct,Complex.mul_re,Complex.mul_im,mul_comm]
    simpa only [sig,white_eval,same] using (bound a v (aa.trans kr) (vv.trans kd))
  · intro a ha
    refine ⟨?_,?_⟩
    · intro z hz
      have zz : (∑i,((σ⁻¹ • z) i)^2)=energy σ z :=by simp [energy,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
      change ‖applySource _ (whitePoly L P)‖≤P0
      rw [show applySource (whiteZ A a (σ⁻¹ • z)) (whitePoly L P)=applySource (contour a (σ⁻¹ • z)) P from white_cancel A L ab _ _]
      exact bound _ _ (ha.trans hr) (zz▸hz)
    · intro v hv z hz
      let x:=fun i=>a i-v i*z.im
      let y:=fun i=>v i*z.re
      have e (i:Fin k):contour x y i=(a i:ℂ)+((v i:ℂ)*Complex.I)*z :=by apply Complex.ext <;> simp [x,y,contour,Complex.mul_re,Complex.mul_im,sub_eq_add_neg]
      have we:(fun j=>(whiteReal A a j:ℂ)+((whiteReal A v j:ℂ)*Complex.I)*z)=whiteZ A x y:=by
        funext j
        simp only [whiteReal,whiteZ,e,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,add_mul,Finset.sum_add_distrib]
        congr 1;apply Finset.sum_congr rfl;intro i _;ring
      have zle (t:ℝ) (b:|t|≤‖z‖) : t^2≤1:=by
        rw [hz] at b
        rw [←sq_abs];simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg t) b 2
      have vs (t:ℝ): (∑i,(v i*t)^2)=t^2:=by simp only [mul_pow,←Finset.sum_mul,hv,one_mul]
      have ex : (∑i,(x i)^2)≤2*r+2:=by
        calc _ ≤ ∑i,(2*(a i)^2+2*(v i*z.im)^2) := by
                   apply Finset.sum_le_sum;intro i _;dsimp [x];nlinarith only [sq_nonneg (a i+v i*z.im)]
             _ = 2*∑i,(a i)^2+2*z.im^2 :=by rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,vs]
             _ ≤ _ :=by linarith only [ha,zle z.im (Complex.abs_im_le_norm _)]
      have sy:(∑i,(y i)^2)≤d^2:=by
        rw [show (∑i,(y i)^2)=z.re^2 from vs _]
        exact (zle z.re (Complex.abs_re_le_norm _)).trans (by nlinarith only [d1,sq_nonneg (d-1)])
      rw [we];change ‖applySource _ (whitePoly L P)‖≤P0
      rw [show applySource (whiteZ A x y) (whitePoly L P)=applySource (contour x y) P from white_cancel A L ab _ _]
      exact bound _ _ (ex.trans rot) sy
end SelfNormalized.CutProjection
