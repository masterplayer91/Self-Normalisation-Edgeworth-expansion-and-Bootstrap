import SignedExponential
noncomputable section
open Complex MeasureTheory Metric Real
open scoped BigOperators NNReal
namespace SelfNormalized.CutProjection
set_option maxHeartbeats 700000

/-- The degree-eight frequency factor integrates against Gaussian damping
without introducing a logarithm at either endpoint of the moderate range. -/
theorem weighted_gaussian_damping (s:ℝ) {h:ℝ} (h1:1≤h):
    (1+|s|/h)^8*Real.exp (-s^2/2) ≤ (256*(1+256*24):ℝ)*Real.exp (-s^2/4):=by
  have hp:0<h:=by linarith
  have s0:0≤|s|:=abs_nonneg s
  have u:|s|/h≤|s|:=div_le_self s0 h1
  have U:0≤1+|s|/h:=by positivity
  let H:=max 1 |s|
  have hH:0≤H:=(by dsimp [H];linarith only [le_max_left 1 |s|])
  have h2:1+|s|/h≤2*H:=by linarith only [u,le_max_left 1 |s|,le_max_right 1 |s|]
  have w:H^8≤1+|s|^8:=by unfold H;rcases le_total 1 |s| with hb|hb <;>simp [max_eq_left,max_eq_right,hb,pow_nonneg s0]
  have pw:=pow_le_pow_left₀ U h2 8
  have pw2:(1+|s|/h)^8≤256*(1+|s|^8):=by
    calc _ ≤ (2*H)^8 :=pw
         _=256*H^8:=by ring
         _≤_:=by gcongr
  let t:=s^2/4
  have t0:0≤t:=by dsimp [t];positivity
  have ft: t^4/24≤Real.exp t:=by simpa using Real.pow_div_factorial_le_exp t t0 4
  have s8:|s|^8=256*t^4:=by dsimp [t];rw [show (8:ℕ)=2*4 by decide,pow_mul,sq_abs];ring
  have bound:256*(1+|s|^8)≤256*(1+256*24)*Real.exp t:=by
    rw [s8];linarith only [ft,Real.one_le_exp t0]
  have e:=mul_le_mul_of_nonneg_right (pw2.trans bound) (Real.exp_pos (-s^2/2)).le
  apply e.trans_eq
  rw [mul_assoc,←Real.exp_add];dsimp [t];congr 2;ring

/-- Separation of the moderate endpoint from the central Gaussian
frequency. In particular n h^q r^q may be of constant order while
the tail cost on frequencies of size sqrt(log n) stays bounded. -/
theorem adaptive_cost_split {q h u:ℝ} (h1:1≤h) (q8:q≤8) (u0:0≤u):
    h^q*(1+u/h)^8≤256*(h^q+u^8):=by
  have hp:0<h:=by linarith
  have n:0≤u/h:=div_nonneg u0 hp.le
  let H:=max 1 (u/h)
  have pw:(1+u/h)^8≤256*H^8:=by
    calc _ ≤ (2*H)^8:=pow_le_pow_left₀ (by positivity) (by dsimp [H];linarith only [le_max_left 1 (u/h),le_max_right 1 (u/h)]) _
         _ = _ := by ring
  have hq:0≤h^q:=Real.rpow_nonneg hp.le _
  calc _ ≤ h^q*(256*H^8):=mul_le_mul_of_nonneg_left pw hq
       _ ≤ _:=by
         rcases le_total 1 (u/h) with g|g
         · rw [show H=u/h from max_eq_right g,div_pow]
           have t:h^q≤h^8:=by rw [←rpow_natCast h 8];exact rpow_le_rpow_of_exponent_le h1 q8
           have hh:h^q*u^8/h^8≤u^8:=(div_le_iff₀ (pow_pos hp _)).mpr ((mul_le_mul_of_nonneg_right t (pow_nonneg u0 _)).trans_eq (mul_comm ..))
           calc _=256*(h^q*u^8/h^8):=by ring
                _≤256*u^8:=by gcongr
                _≤_:=by linarith only [hq]
         · rw [show H=1 from max_eq_left g,one_pow];nlinarith only [pow_nonneg u0 8]
end SelfNormalized.CutProjection
