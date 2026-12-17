import DiskCost
noncomputable section
open Real Filter
open scoped BigOperators NNReal
set_option maxHeartbeats 700000
namespace SelfNormalized.CutProjection
open Specification Experiments ProjectionDisk RowCoefficient

/-- Simultaneous low-disk radii for a physical cutoff growing as D/log D.
Each of the bounds is uniform over the ambient dimension. -/
theorem retained_disk_radii {B C:ℝ} (B0:0<B) (C1:1≤C) :
    ∀ᶠ d:ℝ in atTop, ∀(k:ℕ) (l:ℝ), 1≤l → (k:ℝ)≤C*d →
    let rv:=d^(1/8:ℝ)
    let R:=d^(1/4:ℝ)
    let L:=l*d^(5/2:ℝ)
    let u:=(l*d^(5/4:ℝ))⁻¹
    let m:=physicalCap B d
    2≤R ∧ rv≤R ∧ 0<u ∧ 4*u≤1 ∧ R*u<1 ∧ 0<L ∧ d^(5/4:ℝ)≤L*u ∧
       4*(m:ℝ)≤L*(R*u) ∧ Real.exp 1*((k:ℝ)+m)≤L*(R*u)/2 ∧ R*u=(d*l)⁻¹ :=by
  filter_upwards [eventually_ge_atTop (4:ℝ), capEventually B0 (show 1≤(1:ℝ) by norm_num) 0,
      (tendsto_rpow_atTop (by norm_num :(0:ℝ)<1/8)).eventually_ge_atTop 2,
      (tendsto_rpow_atTop (by norm_num :(0:ℝ)<1/2)).eventually_ge_atTop (2*exp 1*(C+1)+4)] with d d4 cap rv2 big
  intro k l hl hk rv R L u m
  have d0:0<d:=by linarith
  have l0:0<l:=by linarith
  have sq:rv≤R:=rpow_le_rpow_of_exponent_le (by linarith only [d4]:1≤d) (by norm_num)
  have R2:2≤R:=rv2.trans sq
  have Rpos:0<R:=by linarith
  have pow5:d^(5/4:ℝ)=d*R:=by rw [show (5/4:ℝ)=1+1/4 by norm_num,rpow_add d0,rpow_one]
  have pow10:d^(5/2:ℝ)=(d*R)^2:=by rw [←pow5,←rpow_mul_natCast d0.le];norm_num
  have v:u=(l*d*R)⁻¹:=by dsimp [u];rw [pow5,mul_assoc]
  have Lu:L*u=d*R:=by dsimp [L];rw [v,pow10];field_simp <;> ring
  have Ru:R*u=(d*l)⁻¹:=by rw [v];field_simp <;> ring
  have RR:R^2=d^(1/2:ℝ):=by dsimp [R];rw [←rpow_mul_natCast d0.le];norm_num
  have LRu:L*(R*u)=d*R^2:=by rw [show L*(R*u)=L*u*R by ring,Lu];ring
  have dl:1<d*l:=by nlinarith only [d4, mul_le_mul_of_nonneg_left hl d0.le]
  have u0:0<u:=by rw [v];positivity
  have u4:4*u≤1:=by rw [v,←div_eq_mul_inv,div_le_one (by positivity)];nlinarith only [d4,mul_le_mul_of_nonneg_left hl d0.le,mul_le_mul_of_nonneg_left (show 1≤R by linarith only [R2]) (mul_nonneg l0.le d0.le)]
  have mD:(m:ℝ)≤d:=cap.2.2
  have b4:4≤R^2:=by
    rw [RR]
    have ee:0≤2*exp 1*(C+1):=by positivity
    linarith only [big,ee]
  have bE:2*exp 1*(C+1)≤R^2:=by rw [RR];linarith only [big]
  refine ⟨R2,sq,u0,u4,(Ru▸(inv_lt_one₀ (by positivity)).mpr dl),by unfold L;positivity,
    (Lu.trans pow5.symm).ge,?_,?_,Ru⟩
  · rw [LRu];nlinarith only [mD,mul_le_mul_of_nonneg_left b4 d0.le]
  · rw [LRu]
    have z:exp 1*((k:ℝ)+m) ≤ exp 1*((C+1)*d) := mul_le_mul_of_nonneg_left (by linarith only [mD,hk]) (exp_pos _).le
    nlinarith only [z,mul_le_mul_of_nonneg_right bE d0.le]
end SelfNormalized.CutProjection
