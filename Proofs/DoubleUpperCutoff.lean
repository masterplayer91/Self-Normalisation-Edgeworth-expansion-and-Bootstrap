import NestedRankInversion
import CubicLevelControl
open MeasureTheory Real Set
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
open Experiments Specification EmpiricalPrice

/-- Exact empirical quantile at the genuine second-level calibrated level:
the first fitted quantile correction is reduced by the inverse Gaussian
slope times the fitted coverage bias. Uniform constants precede the array.
No continuity or interpolation of either empirical CDF appears. -/
theorem calibrated_cutoff_expansion {η C J Q r:ℝ}(rp₀:0<r)(ep:0<η)(el:η≤1/2)(cn:0≤C)(jn:0≤J)(qn:0≤Q):
    ∃δ V:ℝ,0<δ ∧ 0<V ∧ ∀{n p:ℕ}[NeZero n][NeZero p](x:Rows n p)(target:Target)
    {a s e d:ℝ},a∈Icc η (1-η)→0≤s→0<e→s^2≤e→e≤δ→|d|≤Q→
    ∀(q B K:ℝ→ℝ),|B a|≤C*s→
    (∀u∈Icc (η/2) (1-η/2),|B u-B a|≤C*s*|u-a|)→
    (∀u∈Icc (η/2) (1-η/2),|K u-K a|≤C*s*|u-a|)→
    (∀u∈Icc (η/2) (1-η/2),|u-a|≤r→|q u-q a-d*(u-a)|≤Q*(u-a)^2)→
    (∀u∈Icc (η/2) (1-η/2),|outerCoverage empirical target x u-(u+B u)|≤J*e)→
    (∀u∈Icc (η/2) (1-η/2),|cutoff empirical target x u-(q u+K u)|≤J*e)→
    |cutoff empirical target x (calibratedLevel empirical target x η a)-
       (q a+K a-d*B a)|≤V*e:=by
  let R:=2*(J+C^2+1)
  have rp:0<R:=by dsimp [R];positivity
  obtain ⟨δ,δp,tol⟩:=quartic_tolerance (lt_min ep rp₀) cn rp.le
  let V:=1+J+Q*(2*C^2+2*R^2)+C*(C+R)+Q*R
  have vp:0<V:=by dsimp [V];positivity
  refine ⟨δ,V,δp,vp,?_⟩
  intro n p _ _ x target a s e d ac sn en sq sm db q B K ba Blip Klip qt curve raw
  obtain ⟨e1,s1,ss,margin⟩:=tol sn en sm sq
  have mη:C*s+R*e≤η/2:=margin.trans (by linarith only [min_le_left η r])
  let t:=calibratedLevel empirical target x η a
  let Δ:=t-a
  have ti:t∈Icc (η/2) (1-η/2):=AlgorithmBridge.calibrated_rank_mem empirical target x (by linarith) a
  have lev:|Δ+B a|≤R*e:=fitted_calibration_level x target ep ac cn jn sn en sq ss mη B ba Blip curve
  have dbd:|Δ|≤C*s+R*e:=by
    rw [show Δ=Δ+B a-B a by ring];apply (abs_sub ..).trans;linarith only [ba,lev]
  have dq:Δ^2≤(2*C^2+2*R^2)*e:=by
    have q0:=pow_le_pow_left₀ (abs_nonneg Δ) dbd 2;rw [sq_abs] at q0
    have e2:e^2≤e:=by nlinarith only [mul_le_mul_of_nonneg_left e1 en.le]
    nlinarith only [q0,sq_nonneg (C*s-R*e),mul_le_mul_of_nonneg_left sq (sq_nonneg C),
        mul_le_mul_of_nonneg_left e2 (sq_nonneg R)]
  have mix:s*|Δ|≤(C+R)*e:=by
    nlinarith only [mul_le_mul_of_nonneg_left dbd sn,mul_le_mul_of_nonneg_left sq cn,
      mul_le_mul_of_nonneg_right s1 (mul_nonneg rp.le en.le)]
  have kerr:= (Klip t ti).trans ((show C*s*|Δ|≤C*((C+R)*e) from by
    nlinarith only [mul_le_mul_of_nonneg_left mix cn]))
  have narrow:|Δ|≤r:=dbd.trans (margin.trans (by linarith only [min_le_right η r,rp₀]))
  have qerr:= (qt t ti narrow).trans (mul_le_mul_of_nonneg_left dq qn)
  have derr:|d*(Δ+B a)|≤Q*(R*e):=by rw [abs_mul];exact mul_le_mul db lev (abs_nonneg _) qn
  let u:=cutoff empirical target x t-(q t+K t)
  let v:=q t-q a-d*Δ
  let w:=K t-K a
  have eq:cutoff empirical target x t-(q a+K a-d*B a)=((u+v)+w)+d*(Δ+B a):=by
    dsimp [u,v,w,Δ];ring
  rw [eq]
  calc |u+v+w+d*(Δ+B a)| ≤ (|u|+|v|)+|w|+|d*(Δ+B a)|:=
        (abs_add_le ..).trans (add_le_add_right ((abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)) _)
       _ ≤ V*e:=by
        dsimp only [V]
        have rawt:|u|≤J*e:=raw t ti
        have q0:|v|≤Q*((2*C^2+2*R^2)*e):=qerr
        have k0:|w|≤C*((C+R)*e):=kerr
        nlinarith only [rawt,q0,k0,derr,en.le]
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.calibrated_cutoff_expansion
