import PaperVerified
namespace SelfNormalized.FirstOmittedTerm
open Real Specification Experiments Manuscript Matrix
open scoped BigOperators
noncomputable section

theorem tail_le_power (k n p : ℕ) (hk : 1≤k) (hn : 0<n) (hp : 0<p) :
    tailScale n p ((k:ℝ)+2) ≤ (wScale n p)^k := by
  have nk : (1:ℝ)≤k:=by exact_mod_cast hk
  have np : 0<(n:ℝ):=by exact_mod_cast hn
  have el : 1≤ell p:=by unfold ell;linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp)]
  unfold wScale tailScale
  rw [div_pow,←rpow_natCast (ell p^(3/2:ℝ)),←rpow_mul (by linarith : 0≤ell p),
    sqrt_eq_rpow,←rpow_natCast ((n:ℝ)^(1/2:ℝ)),←rpow_mul np.le]
  rw [show ((k:ℝ)+2-2)/2=(1/2:ℝ)*k by ring]
  exact div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le el (by linarith)) (rpow_nonneg np.le _)

/-- Quantitative replacement of the actual s-term error by the first omitted
population coefficient, using one further expansion at its integer endpoint. -/
theorem remainder (s : ℕ) (ss : 2≤s) {M κ K b ρ:ℝ} (m0:0≤M) (kp:0<κ) (Kp:0<K)
    (bp:0<b) (r0:0≤ρ) (r1:ρ<1) :
    ∃ C S:ℝ, 0<C ∧ 0<S ∧ ∀(n p:ℕ),0<n→0<p→∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ),
    standardRows P→momentBound P ((s:ℝ)+4) M→spectralBounds P κ K→
    (∀i j,(∑l,A i l*A j l)=correl P i j)→projectedGap P ⌈S*(1+log n)⌉₊ b ρ→
    ∀B,isRectangle B →
    |(rectangleMass P n B-expansion P A B s n)-
       ((sqrt n)⁻¹)^s*signedCoefficient P A B (s+1) s| ≤ C*(wScale n p)^(s+1) := by
  obtain ⟨C,S,cp,sp,H⟩:=higher_order_margin (s+1) (by omega) (δ:=1) (ε:=1)
    (by norm_num) (by norm_num) (by norm_num) m0 kp Kp bp r0 r1
  refine ⟨2*C,S,by positivity,sp,?_⟩
  intro n p hn hp P A std mom spec fac gap B rect
  have hm : momentBound P (((s+1:ℕ):ℝ)+1+1+1) M := by convert mom using 1 <;> push_cast <;> ring
  have h:=H n p hn hp P A std hm spec fac gap B rect
  have eq : ((s+1:ℕ):ℝ)+1+1=((s+1:ℕ):ℝ)+2:=by ring
  rw [eq] at h
  rw [sub_sub,←expansionNext P A B (by omega : 0<s)]
  have small:=tail_le_power (s+1) n p (by omega) hn hp
  linarith [mul_le_mul_of_nonneg_left small cp.le]
end
end SelfNormalized.FirstOmittedTerm
#print axioms SelfNormalized.FirstOmittedTerm.remainder
