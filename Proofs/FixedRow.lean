import FixedCubic
import SignedExponential
open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.FixedDimension
open Specification Experiments EndpointVariance CutProjection ProjectionDisk RowCoefficient

def tangent {p} (J:Finset (Fin p)) (τ r:ℝ) (t:Vec p) (z:Fin p→ℂ) (y:Vec p):ℂ :=
   ∑i∈J,z i*(r:ℂ)*((truncate τ (y i)-t i*r/2*((truncate τ (y i))^2-1):ℝ):ℂ)

def rowCost (k:ℕ) (M Y τ q:ℝ):ℝ:=(24+136*exp (2*k)/24)*((1+k*M)*((k:ℝ)*Y)^8*τ^(-q))

theorem tangent_log {p} (P:RowLaw p) (J:Finset (Fin p)) (jpos:J.Nonempty) (t:Vec p) (z:Fin p→ℂ)
    {q M τ r h Y:ℝ} (hq:3≤q) (q4:q≤4) (mom:momentBound P q M) (std:standardRows P)
    (τ1:1≤τ) (r0:0<r) (h1:1≤h) (y1:1≤Y)
    (tx:∀i∈J,0≤t i ∧ t i≤h) (zr:∀i∈J,abs ((z i).re)≤h) (zb:∀i∈J,‖z i‖≤h*Y)
    (hτ:r*h*τ=1) :
    let G:=(r:ℂ)^2*refQuad P J z+(r:ℂ)^3*firstTerm P J t z
    let D:=rowCost J.card M Y τ q
    let F:=∫x,Complex.exp (tangent J τ r t z x) ∂(P:Measure (Vec p))
    ‖G‖+D≤1/2 → F≠0 ∧ ‖Complex.log F-G‖≤D+(‖G‖+D)^2 :=by
  intro G D F budget
  let k:ℝ:=J.card
  let a:Fin p→ℂ:=fun i=>z i*(r:ℂ)
  let b:Fin p→ℂ:=fun i=> -(t i:ℂ)*z i*(r:ℂ)^2/2
  let e:=r*h*Y
  let E:=k*e
  have k1:1≤k:=by dsimp [k];exact_mod_cast Finset.card_pos.mpr jpos
  have k0:0≤k:=by linarith
  have h0:0≤h:=by linarith
  have Y0:0≤Y:=by linarith
  have e0:0≤e:=by dsimp [e];positivity
  have E0:0≤E:=mul_nonneg k0 e0
  have EY:E*τ=k*Y:=by dsimp [E,e];linear_combination k*Y*hτ
  have sa:sourceMass J a≤E:=by
    apply (Finset.sum_le_sum (fun i hi=>show ‖a i‖≤e from by
      simp only [a,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r0]
      exact (mul_le_mul_of_nonneg_right (zb i hi) r0.le).trans_eq (by ring))).trans
    simp [E,k]
  have sb0:sourceMass J b≤k*(e^2/2):=by
    apply (Finset.sum_le_sum (fun i hi=>show ‖b i‖≤e^2/2 from by
      simp only [b,norm_div,norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tx i hi).1,abs_of_pos r0]
      norm_num
      have xh:t i≤h*Y:=(tx i hi).2.trans (le_mul_of_one_le_right h0 y1)
      have v:=mul_le_mul_of_nonneg_right (mul_le_mul xh (zb i hi) (norm_nonneg _) (mul_nonneg h0 Y0)) (sq_nonneg r)
      dsimp [e];nlinarith only [v])).trans_eq
    simp [k]
  have sb:2*sourceMass J b≤E^2:=by dsimp [E];nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr k1) k0) (sq_nonneg e)]
  let U:=fun y=>complexLinear J a τ y+complexSquares J b τ y
  have expr(y:Vec p):U y=tangent J τ r t z y:=by
    dsimp only [U,complexLinear,complexSquares,tangent,a,b];rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;push_cast;ring
  have u2(y:Vec p):(U y).re≤2*k:=by
    rw [expr];unfold tangent;rw [Complex.re_sum]
    apply (Finset.sum_le_sum (fun i hi=>show _≤(2:ℝ) from ?_)).trans_eq (by simp [k];ring)
    let v:=truncate τ (y i)
    let W:=v-t i*r/2*(v^2-1)
    have tp:0<τ:=by linarith
    have vt:|v|≤τ:=by unfold v truncate;split_ifs with hy <;> simp [hy,tp.le]
    have tv:v^2≤τ^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) vt 2
    have vv:|v^2-1|≤τ^2:=abs_le.mpr ⟨by nlinarith [sq_nonneg v],by linarith⟩
    have cp:0≤t i*r/2:=by exact div_nonneg (mul_nonneg (tx i hi).1 r0.le) (by norm_num)
    have xr:t i*r*τ≤1:=by nlinarith only [mul_le_mul_of_nonneg_right ((tx i hi).2) (mul_nonneg r0.le tp.le), hτ]
    have vs:|t i*r/2*(v^2-1)|≤τ:=by rw [abs_mul,abs_of_nonneg cp];nlinarith only [mul_le_mul_of_nonneg_left vv cp,mul_le_mul_of_nonneg_right xr tp.le,tp.le]
    have wt:|W|≤2*τ:=by linarith [abs_sub v (t i*r/2*(v^2-1))]
    change ((z i*(r:ℂ)*(W:ℂ)).re≤2)
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,mul_zero,sub_zero,zero_mul]
    have bd:=mul_le_mul (zr i hi) wt (abs_nonneg _) h0
    have ub:=le_abs_self ((z i).re*W);rw [abs_mul] at ub
    nlinarith only [mul_le_mul_of_nonneg_right (ub.trans bd) r0.le,hτ]
  have eq:=signed_loads P J t z r hq mom std
  let w:=averagedCoeffs (P:Measure (Vec p)) (linearForm J a) (squareForm J b)
  have eq':w 0+w 1+w 2=G:=eq
  have raw:=adaptive_log_control P J jpos a b τ1 hq q4 mom (one_le_mul_of_one_le_of_one_le k1 y1) E0 EY.le sa sb (show 0≤2*k by positivity) u2
  change ‖w 0+w 1+w 2‖+D≤1/2 → (∫x,Complex.exp (U x) ∂(P:Measure (Vec p)))≠0 ∧
    ‖Complex.log (∫x,Complex.exp (U x) ∂(P:Measure (Vec p)))-(w 0+w 1+w 2)‖≤D+(‖w 0+w 1+w 2‖+D)^2 at raw
  rw [eq'] at raw
  simpa only [F,expr] using raw budget

theorem tangent_nfold {p} (n:ℕ) (P:RowLaw p) (J:Finset (Fin p)) (jpos:J.Nonempty) (t:Vec p) (z:Fin p→ℂ)
    {q M τ r h Y:ℝ} (hq:3≤q) (q4:q≤4) (mom:momentBound P q M) (std:standardRows P)
    (τ1:1≤τ) (r0:0<r) (h1:1≤h) (y1:1≤Y) (scale:(n:ℝ)*r^2=1)
    (tx:∀i∈J,0≤t i ∧ t i≤h) (zr:∀i∈J,abs ((z i).re)≤h) (zb:∀i∈J,‖z i‖≤h*Y) (hτ:r*h*τ=1) :
    let Q:=refQuad P J z;let K:=(r:ℂ)*firstTerm P J t z
    let B:=(r:ℂ)^2*Q+(r:ℂ)^2*K
    let D:=rowCost J.card M Y τ q;let η:=D+(‖B‖+D)^2
    let F:=∫x,Complex.exp (tangent J τ r t z x) ∂(P:Measure (Vec p))
    ‖B‖+D≤1/2 → (n:ℝ)*η≤1 → ‖K‖≤1 →
    ‖F^n-Complex.exp Q*(1+K)‖≤exp Q.re*(2*exp 1*(n*η)+‖K‖^2) :=by
  intro Q K B D η F bud nb kb
  have eq:B=(r:ℂ)^2*refQuad P J z+(r:ℂ)^3*firstTerm P J t z:=by dsimp [B,Q,K];ring
  have log:=tangent_log P J jpos t z hq q4 mom std τ1 r0 h1 y1 tx zr zb hτ
  rw [←eq] at log
  have raw:=log bud
  have scl:(n:ℂ)*(r:ℂ)^2=1:=by exact_mod_cast scale
  apply adaptive_row_nfold n F B Q K raw.1 _ raw.2 nb kb
  dsimp [B];linear_combination (Q+K)*scl
end SelfNormalized.FixedDimension
