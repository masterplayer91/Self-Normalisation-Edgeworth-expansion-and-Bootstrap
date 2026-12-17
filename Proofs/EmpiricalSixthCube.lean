import FixedPopulationCube
import EmpiricalLiftProjection
open Real MeasureTheory
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification EmpiricalCube Manuscript

/-- Exact cancellation of the odd terms at an absolute-maximum cube for every
row distribution and every choice of threshold, even before taking limits. -/
theorem four_term_cube {p:ℕ}(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)
    (t:ℝ)(n:ℕ)(np:0<n):
    expansion P A (cube t) 4 n=gaussianBoundary A (cube t) 0+signedCoefficient P A (cube t) 4 2/n:=by
  have z (x:Vec p): -x∈cube t ↔ x∈cube t:=by simp [cube]
  have o1:=CoefficientParity.oddCoefficient_zero P A z 4 0
  have o3:=CoefficientParity.oddCoefficient_zero P A z 4 1
  have nn:0≤(n:ℝ):=Nat.cast_nonneg _
  norm_num at o1 o3
  simp [expansion,Finset.sum_range_succ,o1,o3,inv_pow,sq_sqrt nn,div_eq_inv_mul]

private theorem cutoff6 {n p:ℕ} (hn:0<n)(hp:0<p):
    cutoffScale 4 n p 6≤1+2*log n:=by
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  have np:0<(n:ℝ):=by positivity
  have l1:1≤ell p:=by unfold ell;linarith [log_nonneg (by exact_mod_cast hp:1≤(p:ℝ))]
  have b6:tailScale n p 6=(ell p)^3/(n:ℝ)^2:=by norm_num [tailScale] <;> rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have low:1/(n:ℝ)^2≤tailScale n p 6+(wScale n p)^4:=by
    rw [b6]; exact (div_le_div_of_nonneg_right (one_le_pow₀ l1) (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  have pos:0<tailScale n p 6+(wScale n p)^4:=lt_of_lt_of_le (by positivity) low
  have inv:(tailScale n p 6+(wScale n p)^4)⁻¹≤(n:ℝ)^2:=by
    rw [inv_le_iff_one_le_mul₀ pos];simpa [np.ne',mul_comm] using mul_le_mul_of_nonneg_right low (sq_nonneg (n:ℝ))
  have lg:=Real.log_le_log (inv_pos.mpr pos) inv
  rw [log_pow] at lg
  exact add_le_add_left (max_le (by linarith [log_nonneg n1]) (by simpa using lg)) 1

/-- The raw fixed-p cube cdf at the exact sixth moment admits a genuine
even Edgeworth expansion, with the logarithmic factor inherited from
Theorem 2.5. This statement uses the C4 hypothesis of Theorem 3.4 itself. -/
theorem raw_sixth_cube (p:ℕ)(pp:0<p){M κ K b ρ:ℝ}(M0:0≤M)(kp:0<κ)(Kp:0<K)
    (bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃C:ℝ,0<C ∧ ∀n:ℕ,0<n → ∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ),
    standardRows P → momentBound P 6 M → spectralBounds P κ K → (∀i j,(∑l,A i l*A j l)=correl P i j) →
    liftGap P 4 b ρ → ∀t:ℝ,|rectangleMass P n (cube t)-(gaussianBoundary A (cube t) 0+signedCoefficient P A (cube t) 4 2/n)|≤
      C*(1+2*log n)^7/(n:ℝ)^2:=by
  obtain ⟨C,cstar,cpos,_,th⟩:=higher_order 4 (by decide) (δ:=1) (by norm_num) (by norm_num) M0 kp Kp bp r0 r1
  let L:=ell p
  have l1:1≤L:=by dsimp [L,ell];linarith [log_nonneg (by exact_mod_cast pp:1≤(p:ℝ))]
  let W:=(L^(3/2:ℝ))^4
  have wp:0<W:=by dsimp [W];exact pow_pos (rpow_pos_of_pos (by linarith) _) _
  have lp:0<L:=by linarith
  refine ⟨C*(W+L^3),by positivity,?_⟩
  intro n hn P A std mom spec fac gap t
  have g:=EmpiricalLiftProjection.projected_of_lift P (by decide:2≤4) gap
  have h:=th n p hn pp P A std (by convert mom using 1 <;> norm_num) spec fac (g _) (cube t) (cube_rectangle t)
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  have a1:1≤1+2*log (n:ℝ):=by linarith [log_nonneg n1]
  have wg:(wScale n p)^4=W/(n:ℝ)^2:=by
    rw [wScale,div_pow,show ((sqrt (n:ℝ))^4)=((sqrt (n:ℝ))^2)^2 by ring,sq_sqrt (Nat.cast_nonneg _)]
  rw [four_term_cube P A t n hn] at h
  norm_num only [Nat.cast_ofNat,show (4:ℝ)+1+1=6 by norm_num,show (6:ℝ)+1=7 by norm_num] at h
  rw [show (7:ℝ)=((7:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h
  rw [wg,show tailScale n p 6=L^3/(n:ℝ)^2 by norm_num [tailScale,L] <;> rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]] at h
  have cut0:0≤cutoffScale 4 n p 6:= by unfold cutoffScale;linarith [le_max_left (0:ℝ) (Real.log ((tailScale n p 6+(wScale n p)^4)⁻¹))]
  have pw:=pow_le_pow_left₀ cut0 (cutoff6 hn pp) 7
  have j:=one_le_pow₀ a1 (n:=7)
  calc _≤_:=h
       _≤C*(W/(n:ℝ)^2*(1+2*log (n:ℝ))^7+(L^3/(n:ℝ)^2)*(1+2*log (n:ℝ))^7):=by
           apply mul_le_mul_of_nonneg_left _ cpos.le
           exact add_le_add (le_mul_of_one_le_right (by positivity) j) (mul_le_mul_of_nonneg_left pw (by positivity))
       _=_:=by ring

/-- A fixed positive extra moment removes the logarithm in the same raw
cube estimate, even at the integer moment endpoint. -/
theorem raw_sixth_margin (p:ℕ)(pp:0<p){ε M κ K b ρ:ℝ}(ep:0<ε)(M0:0≤M)(kp:0<κ)(Kp:0<K)
    (bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃C:ℝ,0<C ∧ ∀n:ℕ,0<n → ∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ),
    standardRows P → momentBound P (6+ε) M → spectralBounds P κ K → (∀i j,(∑l,A i l*A j l)=correl P i j) →
    liftGap P 4 b ρ → ∀t:ℝ,|rectangleMass P n (cube t)-(gaussianBoundary A (cube t) 0+signedCoefficient P A (cube t) 4 2/n)|≤C/(n:ℝ)^2:=by
  obtain ⟨C,cp,th⟩:=higher_order_margin_fixed 4 p (by decide) pp (δ:=1) (by norm_num) (by norm_num) ep M0 kp Kp bp r0 r1
  refine ⟨C,cp,?_⟩
  intro n hn P A std mom sp fac gap t
  have h:=th n hn P A std (by convert mom using 1 <;> norm_num) sp fac
    (EmpiricalLiftProjection.projected_of_lift P (by decide:2≤4) gap _) (cube t) (cube_rectangle t)
  rw [four_term_cube P A t n hn] at h
  norm_num at h
  exact h
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.raw_sixth_cube
#print axioms SelfNormalized.EmpiricalPrepivot.raw_sixth_margin
