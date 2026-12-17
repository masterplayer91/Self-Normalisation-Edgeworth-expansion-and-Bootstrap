import FixedDamping
import FixedCentralBand
noncomputable section
namespace SelfNormalized.FixedDimension
open MeasureTheory ProbabilityTheory Real Filter Finset
open Specification Experiments CutProjection ProjectionDisk ShiftedInversion
open scoped BigOperators Topology

def tangentTransform {p:ℕ} (n:ℕ) (P:RowLaw p) (τ r:ℝ)(t ξ:Vec p):ℂ:=
  (∫x,Complex.exp (tangent univ τ r t (fun i=>1+(ξ i:ℂ)*Complex.I) x) ∂(P:Measure _))^n

def frozenTransform {p:ℕ} (P:RowLaw p) (r:ℝ) (t ξ:Vec p):ℂ:=
  let z:=fun i=>1+(ξ i:ℂ)*Complex.I
  Complex.exp (refQuad P univ z)*(1+(r:ℂ)*firstTerm P univ t z)

def contourMoment (p:ℕ)(M K:ℝ):=exp (K*p/2)*(1+((p:ℝ)+1)^3*(3*(1+M)))

theorem frozen_envelope {p} (pp:0<p) (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ)
    (t ξ:Vec p) {q M κ K r H:ℝ} (q3:3≤q)(m0:0≤M)(kp:0<κ)(Kp:0<K)(rp:0≤r)(r1:r≤1)
    (h1:1≤H)(ht:∀i,0≤t i ∧ t i≤H)(mom:momentBound P q M)(std:standardRows P)
    (spec:spectralBounds P κ K)(fac:∀i j,(∑k,A i k*A j k)=correl P i j):
    let Y:=1+sqrt (∑i,ξ i^2)
    ‖frozenTransform P r t ξ‖≤(contourMoment p M K*H^3)*Y^8*exp (-(κ/2)*(∑i,ξ i^2)) :=by
  intro Y
  let z:=fun i=>1+(ξ i:ℂ)*Complex.I
  let T:=((p:ℝ)+1)^3*(3*(1+M))
  have yn:1≤Y:=by dsimp [Y];linarith [sqrt_nonneg (∑i,ξ i^2)]
  have z1:1≤H*Y:=one_le_mul_of_one_le_of_one_le h1 yn
  have z0:0≤H*Y:=by linarith
  have tn:0≤T:=by dsimp [T];positivity
  have bound (i:Fin p):‖z i‖≤H*Y:=by
    have sq:ξ i^2≤∑j,ξ j^2:=Finset.single_le_sum (fun j _=>sq_nonneg (ξ j)) (mem_univ i)
    have w:=sqrt_le_sqrt sq;rw [sqrt_sq_eq_abs] at w
    exact (norm_add_le ..).trans ((by simpa [Y] using w : ‖(1:ℂ)‖+‖(ξ i:ℂ)*Complex.I‖≤Y).trans (le_mul_of_one_le_left (by linarith) h1))
  have ne:(univ:Finset (Fin p)).Nonempty:=⟨⟨0,pp⟩,mem_univ _⟩
  have rho:=(GrowingGaussian.population_precision P A kp Kp std spec fac).2.2.2.1
  have budget:=dependent_coeff_budget P univ ne t z q3 mom m0 z0 (fun i _=>bound i)
    (fun i _=>by rw [abs_of_nonneg (ht i).1];exact (ht i).2.trans (le_mul_of_one_le_right (by linarith) yn))
    (fun i _ j _=>by simpa only [←fac,Matrix.mul_apply,Matrix.transpose_apply] using rho i j)
  have load:‖firstTerm P univ t z‖≤T*(H*Y)^3:=by simpa only [T,card_univ,Fintype.card_fin] using budget.2
  have perturb:‖1+(r:ℂ)*firstTerm P univ t z‖≤(1+T)*H^3*Y^8:=by
    apply (norm_add_le ..).trans;rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg rp]
    calc 1+r*‖firstTerm P univ t z‖≤1+T*(H*Y)^3:=add_le_add_left ((mul_le_of_le_one_left (norm_nonneg _) r1).trans load) _
         _≤(1+T)*(H*Y)^3:=by nlinarith only [one_le_pow₀ (n:=3) z1]
         _≤_:=by rw [mul_pow,←mul_assoc];exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ yn (by decide)) (by positivity)
  have expbd:=exp_le_exp.mpr (quadratic_damping P spec ξ)
  dsimp only [frozenTransform];rw [norm_mul,Complex.norm_exp]
  apply (mul_le_mul expbd perturb (norm_nonneg _) (exp_pos _).le).trans_eq
  dsimp [contourMoment,T];rw [show (K*p-κ*∑i,ξ i^2)/2=K*p/2+(-(κ/2))*(∑i,ξ i^2) by ring,exp_add];ring

theorem tangent_zero {p} (n:ℕ) (P:RowLaw p)(t:Vec p)(τ r:ℝ):
    ‖tangentTransform n P τ r t 0‖=(tiltedRow P univ τ r t 1)^n :=by
  let f:=cutPhase univ τ (fun j=>r*(1:Vec p) j) (fun j=> -(r^2)*(1:Vec p) j*t j/2)
  have iden(y):tangent univ τ r t (fun i=>1+((0:Vec p) i:ℂ)*Complex.I) y=(f y:ℂ):=by
    unfold tangent;dsimp [f,cutPhase];push_cast
    apply Finset.sum_congr rfl;intro j _;ring
  have eq:tangentTransform n P τ r t 0=((∫x,exp (f x) ∂(P:Measure _):ℝ):ℂ)^n:=by
    unfold tangentTransform;simp_rw [iden,←Complex.ofReal_exp,integral_complex_ofReal]
  rw [eq,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _=>(exp_pos _).le))]
  rfl

theorem damping_scale {u n r b:ℝ} (un:0≤u)(np:0<n)(bc:0<b)(sc:n*r^2=1):
    (min 1 (b^2)⁻¹)*min u n ≤ n*min 1 (r^2*u/b^2) :=by
  let a:=min 1 (b^2)⁻¹
  have an:0≤a:=by dsimp [a];positivity
  have a1:a≤1:=min_le_left ..
  have ab:a≤(b^2)⁻¹:=min_le_right ..
  rw [mul_min_of_nonneg _ _ np.le,mul_one,show n*(r^2*u/b^2)=u*(b^2)⁻¹ by rw [div_eq_mul_inv];linear_combination u*(b^2)⁻¹*sc]
  apply le_min
  · exact (mul_le_of_le_one_left (le_min un np.le) a1).trans (min_le_right ..)
  · calc _≤(b^2)⁻¹*u:=mul_le_mul ab (min_le_left ..) (le_min un np.le) (by positivity)
         _=_:=mul_comm ..
end SelfNormalized.FixedDimension
