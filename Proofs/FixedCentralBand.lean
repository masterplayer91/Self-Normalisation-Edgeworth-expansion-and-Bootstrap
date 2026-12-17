import FixedNumeric
import PopulationGaussian
open MeasureTheory Set Real Filter
open scoped BigOperators Topology
noncomputable section
namespace SelfNormalized.FixedDimension
open Specification Experiments CutProjection RowCoefficient
/-- A fixed-dimensional central contour, uniform in the threshold, the row law
and the frequency on their respective growing bands. -/
theorem fixed_central_band (p:ℕ) (pp:0<p) {M κ K:ℝ} (m0:0≤M) (kp:0<κ) (Kp:0<K) :
    ∀ᶠ n:ℕ in atTop,∀ (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ) (t ξ:Vec p) (q H:ℝ),
    3≤q → q≤4 → momentBound P q M → standardRows P → spectralBounds P κ K →
    (∀i j,(∑k,A i k*A j k)=correl P i j) →
    (∀i,0≤t i ∧ t i≤H) → 1≤H → H≤(n:ℝ)^(1/64:ℝ) →
    let Y:=1+sqrt (∑i,ξ i^2); let r:=(sqrt n)⁻¹; let τ:=(r*H)⁻¹
    let z:=fun i=>1+(ξ i:ℂ)*Complex.I
    Y≤(n:ℝ)^(1/64:ℝ) →
    ‖(∫x,Complex.exp (tangent Finset.univ τ r t z x) ∂(P:Measure _))^n-
      Complex.exp (refQuad P Finset.univ z)*(1+(r:ℂ)*firstTerm P Finset.univ t z)‖≤
       (exp (K*p/2)*(2*exp 1+1)*finalCost p M)*
        (n:ℝ)^(1-q/2)*H^8*Y^8*exp (-κ*(∑i,ξ i^2)/2) :=by
  have c0:0<finalCost p M:=by dsimp [finalCost,rowPrefactor,coeffCost];positivity
  have cv : Tendsto (fun n:ℕ=>(n:ℝ)^(-(1/4):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop
  have ev:=cv.eventually_lt_const (inv_pos.mpr (show 0<16*finalCost p M by positivity))
  filter_upwards [ev,Filter.eventually_ge_atTop 1] with n sm hn
  intro P A t ξ q H q3 q4 mom std spec fac th h1 hmax Y r τ z ymax
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  have np:0<(n:ℝ):=by linarith
  have hp:0<H:=by linarith
  have hn':0<n:=by omega
  have sp:0<sqrt (n:ℝ):=sqrt_pos.mpr np
  have s1:1≤sqrt (n:ℝ):=by simpa using sqrt_le_sqrt n1
  have rp:0<r:=inv_pos.mpr sp
  have r1:r≤1:=inv_le_one_of_one_le₀ s1
  have sc:(n:ℝ)*r^2=1:=by dsimp [r];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne']
  have rh:r*H≤1:=by
    have hs:H≤sqrt n:=hmax.trans (by rw [sqrt_eq_rpow];apply rpow_le_rpow_of_exponent_le n1;norm_num)
    calc r*H≤r*sqrt n:=mul_le_mul_of_nonneg_left hs rp.le
         _=1:=inv_mul_cancel₀ sp.ne'
  have τ1:1≤τ:=one_le_inv₀ (mul_pos rp hp) |>.mpr rh
  have hτ:r*H*τ=1:=mul_inv_cancel₀ (mul_pos rp hp).ne'
  have y1:1≤Y:=by dsimp [Y];linarith [sqrt_nonneg (∑i, ξ i^2)]
  have rb:(n:ℝ)*r^q=(n:ℝ)^(1-q/2):=by
    dsimp only [r];rw [sqrt_eq_rpow,inv_rpow (rpow_nonneg np.le _),←rpow_mul np.le,←rpow_neg np.le]
    calc (n:ℝ)*(n:ℝ)^(-(1/2*q):ℝ)=(n:ℝ)^(1:ℝ)*(n:ℝ)^(-(1/2*q):ℝ):=by rw [rpow_one]
         _=(n:ℝ)^(1-q/2):=by rw [←rpow_add np];congr 1;ring
  have hy0:0≤H*Y:=mul_nonneg hp.le (by linarith)
  have vu:(n:ℝ)*r^q*(H*Y)^8≤(n:ℝ)^(-(1/4):ℝ):=by
    rw [rb]
    have a: (n:ℝ)^(1-q/2)≤(n:ℝ)^(-(1/2):ℝ):=rpow_le_rpow_of_exponent_le n1 (by linarith)
    have b :=pow_le_pow_left₀ hy0 (mul_le_mul hmax ymax (by linarith) (rpow_nonneg np.le _)) 8
    apply (mul_le_mul a b (pow_nonneg hy0 _) (rpow_nonneg np.le _)).trans_eq
    rw [←rpow_add np,←rpow_mul_natCast np.le,←rpow_add np];norm_num
  have small:16*finalCost p M*((n:ℝ)*r^q*(H*Y)^8)≤1:=(mul_le_mul_of_nonneg_left vu (by positivity)).trans (by
    have sm':(n:ℝ)^(-(1/4):ℝ)<(16*finalCost p M)⁻¹:=sm
    simpa only [mul_inv_cancel₀ (show 16*finalCost p M≠0 by positivity)] using (mul_le_mul_of_nonneg_left sm'.le (show 0≤16*finalCost p M by positivity)))
  have rho:= (GrowingGaussian.population_precision P A kp Kp std spec fac).2.2.2.1
  have ne:(Finset.univ:Finset (Fin p)).Nonempty:=⟨⟨0,pp⟩,Finset.mem_univ _⟩
  have zr (i:Fin p): |(z i).re|≤H:=by simpa [z] using h1
  have zb (i:Fin p):‖z i‖≤H*Y:=by
    have sq:ξ i^2≤∑j,ξ j^2:=Finset.single_le_sum (fun j _=>sq_nonneg (ξ j)) (Finset.mem_univ i)
    have ab:|ξ i|≤sqrt (∑j,ξ j^2):=by simpa only [sqrt_sq_eq_abs] using sqrt_le_sqrt sq
    apply le_trans _ (le_mul_of_one_le_left (show 0≤Y by linarith) h1)
    calc ‖z i‖≤‖(1:ℂ)‖+‖(ξ i:ℂ)*Complex.I‖:=norm_add_le ..
         _≤Y:=by dsimp only [Y];simpa using ab
  have res:=fixed_numeric_band hn' P Finset.univ ne t z q3 q4 m0 mom std τ1 rp r1 h1 y1 sc
    (fun i _=>th i) (fun i _=>zr i) (fun i _=>zb i) hτ (fun i _ j _=>by simpa only [←fac,Matrix.mul_apply,Matrix.transpose_apply] using rho i j)
    (by simpa only [Finset.card_univ,Fintype.card_fin] using small)
  apply res.trans
  simp only [Finset.card_univ,Fintype.card_fin,rb]
  have qp:=exp_le_exp.mpr (quadratic_damping P spec ξ)
  calc _≤exp ((K*p-κ*∑i,ξ i^2)/2)*((2*exp 1+1)*finalCost p M*((n:ℝ)^(1-q/2)*(H*Y)^8)):=mul_le_mul_of_nonneg_right qp (by positivity)
       _=_:=by rw [show (K*p-κ*∑i,ξ i^2)/2=K*p/2+(-κ*(∑i,ξ i^2)/2) by ring,exp_add];ring
end SelfNormalized.FixedDimension
