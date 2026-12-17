import BoundedTiltBand
import BoundedTiltMoment
import FittedPhase
open MeasureTheory Real Complex ProbabilityTheory Finset
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Cramer ShiftedInversion

def linLoad {k Ω}(W:Ω→V k)(a:V k)(x:Ω):ℝ:=∑j,a j*W x j
theorem load_smul {k Ω}(W:Ω→V k)(ξ:V k)(s:ℝ)(x:Ω):
    linLoad W (s • ξ) x=s*linLoad W ξ x:=by simp [linLoad,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_assoc]

def tiltRow {k Ω}[MeasurableSpace Ω](μ:Measure Ω)(f:Ω→ℝ)(W:Ω→V k)(n:ℕ)(ξ:V k):ℂ:=
  ∫x,Complex.exp ((f x:ℂ)+((linLoad W ξ x/sqrt n:ℝ):ℂ)*Complex.I) ∂μ

/-- Primitive vector finite-band estimate for the fitted linearized rows.
The real tilt and the tested frequency are distinct vectors, and the finite
band is imposed directly on the *unweighted* true row. -/
theorem vector_row_plateau {k Ω}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (f:Ω→ℝ)(W:Ω→V k)(fm:Measurable f)(wm:Measurable W)
    {H b D ρ M:ℝ}(hp:0≤H)(fb:∀x,|f x|≤H)(center:∫x,f x ∂μ=0)
    (bp:0<b)(d2:2*b≤D)(r0:0≤ρ)(r1:ρ<1)
    (ann:∀t:V k,b≤‖t‖→‖t‖≤D→‖phi μ (linLoad W t)‖≤ρ)
    (n:ℕ)(hn:0<n)(mom:(n:ℝ)*(∫x,f x^2 ∂μ)≤M)(ξ:V k)(sv:‖ξ‖≤D*sqrt n):
    let τ:=1-Real.exp (-2*H)*(1-ρ)
    let c:=((1-τ^2)/(8*b^2))*min ((k:ℝ)+1)⁻¹ (b^2)
    ‖(tiltRow μ f W n ξ)^n‖≤
      Real.exp ((Real.exp H+2)*M)*Real.exp (-c*min (∑j,(ξ j)^2) n):=by
  intro τ c
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have sn:0<sqrt (n:ℝ):=sqrt_pos.mpr np
  have pay:=nfold_normalizer μ f fm n (ae_of_all _ fb) center mom
  have tt:τ<1:=by dsimp [τ];linarith only [mul_pos (Real.exp_pos (-2*H)) (sub_pos.mpr r1)]
  have tr:0≤τ:=by
    dsimp [τ];apply sub_nonneg.mpr
    apply le_trans (mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (by linarith : -2*H≤0)) (sub_nonneg.mpr r1.le));linarith
  have e0:0≤1-τ^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr tt.le) (add_nonneg zero_le_one tr)]
  by_cases zero:ξ=0
  · subst ξ
    have pos:0≤∫x,Real.exp (f x) ∂μ:=integral_nonneg (fun x=>(Real.exp_pos (f x)).le)
    simpa [tiltRow,linLoad,←Complex.ofReal_exp,integral_complex_ofReal,norm_pow,abs_of_nonneg pos] using pay
  let s:=‖ξ‖
  have sp:0<s:=norm_pos_iff.mpr zero
  let e:=s⁻¹ • ξ
  have en:‖e‖=1:=by dsimp [e];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr sp)]
                         ;exact inv_mul_cancel₀ sp.ne'
  have eq:s • e=ξ :=by dsimp only [e];rw [smul_smul,mul_inv_cancel₀ sp.ne',one_smul]
  let v:=linLoad W e
  have vm:Measurable v:=by change Measurable (fun x=>∑j,e j*W x j);exact Finset.measurable_sum _ (fun j _=>measurable_const.mul ((measurable_pi_apply j).comp wm))
  have eann(t:ℝ)(lo:b≤|t|)(hi:|t|≤D):‖phi μ (fun x=>t*v x)‖≤ρ:=by
    have norm:‖t • e‖=|t|:=by rw [norm_smul,Real.norm_eq_abs,en,mul_one]
    have eq:linLoad W (t • e)=(fun x=>t*v x):=funext (load_smul W e t)
    rw [←eq];exact ann (t • e) (norm ▸ lo) (norm ▸ hi)
  have row:=scalar_row_plateau μ f v fm vm hp fb bp d2 r0 r1 eann n hn s (by rwa [abs_of_pos sp])
  have one:∀x,(s/sqrt n)*v x=linLoad W ξ x/sqrt n:=by intro x;rw [←eq,load_smul];dsimp only [v];ring
  simp_rw [one] at row
  have kp:0<(k:ℝ)+1:=by positivity
  have E:0≤∑j,(ξ j)^2:=sum_nonneg (fun _ _=>sq_nonneg _)
  have ub:∑j,(ξ j)^2≤(k:ℝ)*s^2:=by
    calc _ ≤∑_j:Fin k,s^2:=Finset.sum_le_sum (fun j _=>by
      have d:=norm_le_pi_norm ξ j
      simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) d 2)
         _ = _:=by simp
  let l:=min ((k:ℝ)+1)⁻¹ (b^2)
  let Ecap:=min (∑j,(ξ j)^2) (n:ℝ)
  have Ep:0≤Ecap:=le_min E np.le
  have A:l*Ecap≤s^2:=by
    have u:=mul_le_mul (min_le_left _ (b^2)) (min_le_left (∑j,(ξ j)^2) (n:ℝ)) Ep (inv_pos.mpr kp).le
    apply u.trans;rw [←div_eq_inv_mul];apply (div_le_iff₀ kp).mpr;nlinarith only [ub,sq_nonneg s]
  have B:l*Ecap≤(n:ℝ)*b^2:=by
    dsimp [l,Ecap];exact (mul_le_mul (min_le_right ..) (min_le_right ..) Ep (sq_nonneg _)).trans_eq (mul_comm ..)
  have ec:=mul_le_mul_of_nonneg_left (le_min A B) (div_nonneg e0 (by positivity):(0:ℝ)≤(1-τ^2)/(8*b^2))
  have ex:Real.exp (-((1-τ^2)/(8*b^2))*min (s^2) (n*b^2))≤Real.exp (-c*Ecap):=by
    apply exp_le_exp.mpr; dsimp only [c,l] at *;nlinarith only [ec]
  exact row.trans (mul_le_mul pay ex (Real.exp_pos _).le (Real.exp_pos _).le)

#print axioms vector_row_plateau
end SelfNormalized.EmpiricalCube
