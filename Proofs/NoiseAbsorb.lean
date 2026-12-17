import BandAbsorb

noncomputable section
namespace SelfNormalized.ProjectedSandwich
open Real

/-- Pay the relative Gaussian floor, the L² norm of the signed density and both noise strips
from one additive log budget; all quantities are those of literal_projection_relative. -/
theorem relative_noise_paid (k:ℕ) {a B H α F N E:ℝ} (a0:0≤a) (b0:0≤B) (z0:0≤α)
    (floor:exp (-H)≤F) (wei:N≤exp B) (e0:0≤E)
    (pay:B+H+α+log (1+2*(4*k:ℝ)+sqrt (4*k))≤a) :
    let σ:=exp (-4*a)
    let d:=exp (-2*a)
    let v:=(k:ℝ)*(2*(sqrt (2*π))⁻¹*d)
    let ω:=(k:ℝ)*σ^2/d^2
    let e_:=sqrt (min 1 ((k:ℝ)*(2*(sqrt (2*π))⁻¹*(2*d))))
    E+(E*v+ω+N*(e_+ω))/F ≤ 2*E+exp (-α) := by
  intro σ d v ω e_
  have d0:0<d:=exp_pos _
  have σ0:0<σ:=exp_pos _
  have f0:0<F:=(exp_pos _).trans_le floor
  have pk:0≤(k:ℝ):=Nat.cast_nonneg k
  have edge0:0≤e_:=sqrt_nonneg _
  have pi2:1≤sqrt (2*π):=by rw [←sqrt_one];apply sqrt_le_sqrt;linarith [Real.two_le_pi]
  have y10:0≤(sqrt (2*π))⁻¹:=inv_nonneg.mpr (sqrt_nonneg _)
  have y1:(sqrt (2*π))⁻¹≤1:=(inv_le_one₀ (zero_lt_one.trans_le pi2)).mpr pi2
  have d2:d^2=σ:=by dsimp [d,σ];rw [←exp_nat_mul];congr 1 <;> norm_num <;> ring
  have oe:ω=(k:ℝ)*σ:=by dsimp only [ω];rw [d2];field_simp;ring
  have edge:e_≤sqrt (4*k)*exp (-a):=by
    have da : sqrt d=exp (-a):=by
      rw [←sqrt_sq (exp_pos (-a)).le];congr 1;dsimp only [d];rw [←exp_nat_mul];congr 1 <;> norm_num <;> ring
    rw [←da,←sqrt_mul (by positivity : 0≤4*(k:ℝ))]
    apply sqrt_le_sqrt
    apply (min_le_right ..).trans
    dsimp only [d] at *
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left y1 pk) d0.le]
  have o0:0≤ω:=by rw [oe];positivity
  have o4:ω≤4*k*exp (-4*a):=by rw [oe];dsimp [σ];nlinarith [mul_nonneg pk (exp_pos (-4*a)).le]
  have add:=absorption (show 0≤4*(k:ℝ) by positivity) a0 b0 wei floor o0 o4 edge0 edge pay
  have lp:0<1+2*(4*k:ℝ)+sqrt (4*k):=by positivity
  have aa:H+log (1+2*(4*k:ℝ)+sqrt (4*k))≤2*a:=by linarith
  have unit: 4*(k:ℝ) ≤ exp (2*a-H):=by
    have pk2:4*(k:ℝ)≤1+2*(4*k:ℝ)+sqrt (4*k):=by linarith [sqrt_nonneg (4*(k:ℝ))]
    apply pk2.trans
    rw [←exp_log lp];apply exp_le_exp.mpr;linarith
  have vd:v≤F:=by
    apply le_trans _ floor
    calc _≤ (4*(k:ℝ))*d:=by dsimp [v];nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left y1 pk) d0.le,mul_nonneg pk d0.le]
         _≤ exp (2*a-H)*d:=mul_le_mul_of_nonneg_right unit d0.le
         _=exp (-H):=by dsimp [d];rw [←exp_add];congr 1;ring
  have vv:=mul_le_mul_of_nonneg_left vd e0
  have l:E*v+ω+N*(e_+ω)≤(E+exp (-α))*F:=by linarith [show (E+exp (-α))*F=E*F+exp (-α)*F by ring]
  have h:=(div_le_iff₀ f0).mpr l
  linarith

end SelfNormalized.ProjectedSandwich
