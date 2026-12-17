import FixedFrozenReference
import WhiteTube
open MeasureTheory Set Real Filter
open scoped BigOperators Topology Matrix
noncomputable section
namespace SelfNormalized.FixedDimension
open Specification Experiments CutProjection RowCoefficient OperatorCylinder ProjectionDisk GaussianSymbols
open ProjectedSandwich ShiftedInversion

private theorem frozen_cap {p} (P:RowLaw p) (n:ℕ) : ∀e∈fixedFrozenTerms P n,e.2.length≤3 :=by
  intro e he
  rcases List.mem_cons.mp he with h|h
  · subst e;simp
  · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp h
    exact (lengthLeDegree u.2).trans (CoefficientDegree.edgeJet_degree P 2 1 u hu)

private theorem whitening_coords {p} (A B R:Matrix (Fin p) (Fin p) ℝ) (inv:B*A=1) (fac:A*A.transpose=R)
    {κ:ℝ} (hk:0<κ) (lo:∀v:Vec p,κ*(∑i,v i^2)≤GaussianOrthant.bil R v v)
    (z:Plane p) (hz:∀i,‖z i‖≤1) (j:Fin p):
    ‖∑l,(B l j:ℂ)*z l‖≤2*sqrt ((p:ℝ)/κ) := by
  have b(v:Vec p)(h:∀i,|v i|≤1):|∑l,B l j*v l|≤sqrt ((p:ℝ)/κ):=by
    have sq:((v ᵥ* B) j)^2≤(p:ℝ)/κ:=(Finset.single_le_sum (fun i _=>sq_nonneg ((v ᵥ* B) i)) (Finset.mem_univ j)).trans (inverse_white_bound A B R inv fac hk lo v h)
    simpa only [sqrt_sq_eq_abs,Matrix.vecMul,dotProduct,mul_comm] using sqrt_le_sqrt sq
  have br:=b (fun i=>(z i).re) (fun i=>(Complex.abs_re_le_norm _).trans (hz i))
  have bi:=b (fun i=>(z i).im) (fun i=>(Complex.abs_im_le_norm _).trans (hz i))
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero];linarith

def frozenEnergyBudget (p:ℕ) (M κ:ℝ) :=
  (6:ℝ)*(1+((p:ℝ)+1)^3*(3*(1+M))*(1+2*sqrt ((p:ℝ)/κ))^3)^2

/-- The first frozen Gaussian has a uniformly bounded second moment on the
central threshold window, including general nonzero marginal or mixed skew. -/
theorem frozen_reference_energy {p n:ℕ} (pp:0<p) (hn:0<n) (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ) (t:Vec p)
    {q M κ K H:ℝ} (q3:3≤q) (m0:0≤M) (kp:0<κ) (Kp:0<K) (mom:momentBound P q M)
    (std:standardRows P) (sp:spectralBounds P κ K) (fac:∀i j,(∑l,A i l*A j l)=correl P i j)
    (h1:1≤H) (hmax:H≤(n:ℝ)^(1/64:ℝ)) (th:∀i,|t i|≤H):
    (∫y,(frozenReference P A n t y)^2 ∂factorLaw A)≤frozenEnergyBudget p M κ :=by
  let R:=A*A.transpose
  let B:=frozenInverse A
  let T:=1+2*sqrt ((p:ℝ)/κ)
  let C:=((p:ℝ)+1)^3*(3*(1+M))
  let JP:=canonicalJet B (1:Vec p) t (fixedFrozenTerms P n)
  have T1:1≤T:=by dsimp [T];linarith [sqrt_nonneg ((p:ℝ)/κ)]
  have C0:0≤C:=by dsimp [C];positivity
  have n1:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
  have np:0<(n:ℝ):=by linarith
  have rh:(sqrt n)⁻¹*H^3≤1:=by
    have up:((n:ℝ)^(1/64:ℝ))^3≤sqrt n:=by rw [←rpow_mul_natCast np.le,sqrt_eq_rpow];apply rpow_le_rpow_of_exponent_le n1;norm_num
    calc (sqrt n)⁻¹*H^3≤(sqrt n)⁻¹*sqrt n:=mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by linarith) hmax 3).trans up) (by positivity)
         _=1:=inv_mul_cancel₀ (sqrt_pos.mpr np).ne'
  have gram:R=correl P:=by ext i j;exact fac i j
  have lo (v:Vec p):κ*(∑i,v i^2)≤GaussianOrthant.bil R v v:=by simpa [GaussianOrthant.bil,gram,mul_assoc] using (sp v).1
  obtain ⟨iv,_,_,rho,_⟩:=GrowingGaussian.population_precision P A kp Kp std sp fac
  have inv:= (frozen_inverse A iv).1
  have deg:JP.totalDegree≤3:=(white_degree B _).trans (jetPoly_degree _ _ _ (frozen_cap P n))
  have ne:(Finset.univ:Finset (Fin p)).Nonempty:=⟨⟨0,pp⟩,Finset.mem_univ _⟩
  have hp:0<H:=by linarith
  have T0:0≤T:=by linarith
  have pb (z:Plane p) (hz:∀i,‖z i‖≤1):
      ‖ordinaryPolynomial (fun i=>(coeffOf JP i:ℂ)) (exponentOf JP) z‖≤1+C*T^3:=by
    rw [ordinary_eval]
    change ‖applySource z (whitePoly B _)‖≤_
    rw [white_eval]
    let w:Plane p:=fun j=>∑l,(B l j:ℂ)*z l
    have wb(i:Fin p):‖w i‖≤T:= (whitening_coords A B R inv rfl kp lo z hz i).trans (by dsimp [T];linarith)
    have re:= frozen_symbol P A n t w std q3 mom
    rw [jetPoly_symbol] at re
    have non: symbolGen A w≠0:=Complex.exp_ne_zero _
    have eq:=mul_left_cancel₀ non re
    rw [show applySource w (jetPoly 1 t (fixedFrozenTerms P n))=1+((sqrt n)⁻¹:ℝ)*firstTerm P Finset.univ t w from eq]
    have b:= (dependent_coeff_budget P Finset.univ ne t w q3 mom m0 (mul_nonneg T0 hp.le)
      (fun i _=>(wb i).trans (le_mul_of_one_le_right T0 h1)) (fun i _=>(th i).trans (le_mul_of_one_le_left hp.le T1))
      (fun i _ j _=>gram ▸ rho i j)).2
    simp only [Finset.card_univ,Fintype.card_fin] at b
    apply (norm_add_le ..).trans
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity :0≤(sqrt n)⁻¹)]
    apply add_le_add_left _ 1
    calc (sqrt n)⁻¹*‖firstTerm P Finset.univ t w‖≤(sqrt n)⁻¹*(C*(T*H)^3):=mul_le_mul_of_nonneg_left b (by positivity)
         _=(C*T^3)*((sqrt n)⁻¹*H^3):=by ring
         _≤_:=mul_le_of_le_one_right (mul_nonneg C0 (pow_nonneg T0 _)) rh
  have e:=correlated_wick_energy A B inv (coeffOf JP) (exponentOf JP) (exponents_injective JP)
    (fun i=>(exponent_degree JP i).trans deg) (by norm_num : (0:ℝ)<1) le_rfl (by positivity :0≤1+C*T^3) pb
  simpa only [one_pow,div_one,show ((3:ℕ).factorial:ℝ)=6 by norm_num [Nat.factorial]] using e.2.2
end SelfNormalized.FixedDimension
