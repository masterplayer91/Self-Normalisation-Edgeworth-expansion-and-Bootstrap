import HD44.OrderCost
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {I : Finset (Fin p)} {d : Vec p}

open Counts.SparseRank (order order_bounds)
variable {F Z : ℝ}

theorem cost_three (mn : 0 ≤ M) (kp : 0 < κ) (an : 0 ≤ A) (uq : 1 ≤ q)
    (eu : eps n p ≤ 1) (hf : H ≤ F) (fc : 4*(4+2*M) ≤ F*κ) (fa : 4+2*M+A ≤ F)
    (pay : F*q^3 * eps n p ≤ 1) :
    H*q^3*Dsize n p^2 ≤ n ∧
    (q+1)*coreBound n p M*q ≤ mu n p * (κ/2*n) ∧
    mu n p*(coreBound n p M+A*(q*Dsize n p)) ≤ 1 := by
  have dp := size_lb (n:=n) (p:=p)
  have ep := eps_pos (n:=n) (p:=p)
  have mp := mu_pos (n:=n) (p:=p)
  have qp : 0 < q := by linarith
  have e : Dsize n p*mu n p = eps n p := by rw [←mu_sq,eps];ring
  have q2 : q ≤ q^2 := by nlinarith
  have q3 : q^2 ≤ q^3 := by nlinarith [mul_le_mul_of_nonneg_right uq (sq_nonneg q)]
  refine ⟨?_,?_,?_⟩
  · have a : H*q^3 * eps n p ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf (by positivity)) ep.le).trans pay
    have a' := (mul_le_mul_of_nonneg_right a ep.le).trans (by simpa using eu.trans dp :
      1*eps n p ≤ Dsize n p)
    apply le_of_mul_le_mul_left _ (pow_pos ep 2)
    linarith only [scale_sq (n:=n) (p:=p),mul_le_mul_of_nonneg_right a' (sq_nonneg (Dsize n p))]
  · apply le_of_mul_le_mul_right _ mp
    have c : (q+1)*(4+2*M)*q*eps n p ≤ κ/2*Dsize n p := calc
      _ ≤ 2*(4+2*M)*q^3*eps n p := by
        have rq : (q+1)*q ≤ 2*q^3 := by linarith
        linarith only [mul_le_mul_of_nonneg_right rq (show 0 ≤ (4+2*M)*eps n p by positivity)]
      _ ≤ (F*q^3 * eps n p)*(κ/2) := by
        linarith only [mul_le_mul_of_nonneg_right fc (show 0 ≤ q^3*eps n p by positivity)]
      _ ≤ 1*(κ/2) := mul_le_mul_of_nonneg_right pay (by positivity)
      _ ≤ _ := by nlinarith
    rw [←e] at c
    unfold coreBound
    linarith only [c,congrArg (fun x => κ*x) (mu_sq (n:=n) (p:=p))]
  · have h : 4+2*M+A*q ≤ F*q^3 := calc
      _ ≤ (4+2*M+A)*q^3 := by
        linarith only [mul_le_mul_of_nonneg_left (uq.trans (q2.trans q3))
          (show 0 ≤ 4+2*M by positivity),mul_le_mul_of_nonneg_left (q2.trans q3) an]
      _ ≤ _ := mul_le_mul_of_nonneg_right fa (by positivity)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right h ep.le).trans pay)
    unfold coreBound
    rw [←e]
    exact le_of_eq (by ring)

theorem one_cutoff {c₀ : ℝ} (mn : 0 ≤ M) (kp : 0 < κ) (an : 0 ≤ A)
    (cp : 0 < c₀) (H Z : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ k : ℕ, 1 ≤ (k:ℝ) → k ≤ order n p →
      2 ≤ n ∧ (k:ℝ) ≤ Dsize n p ∧ H ≤ c₀^2*Dsize n p ∧ Z ≤ Dsize n p ∧
      H*(k:ℝ)^3*Dsize n p^2 ≤ n ∧
      ((k:ℝ)+1)*coreBound n p M*k ≤ mu n p * (κ/2*n) ∧
      mu n p*(coreBound n p M+A*((k:ℝ)*Dsize n p)) ≤ 1 := by
  let F := max H (max (4*(4+2*M)/κ) (4+2*M+A))
  have hf : H ≤ F := le_max_left ..
  have fa : 4+2*M+A ≤ F := (le_max_right ..).trans (le_max_right ..)
  have fc : 4*(4+2*M) ≤ F*κ := (div_le_iff₀ kp).mp
    ((le_max_left ..).trans (le_max_right ..))
  let W := max (max 2 (192*F)) (max (H/c₀^2) Z)
  refine ⟨exp (-W)^4, by positivity, ?_⟩
  intro n p hn hp rate k kp' ku
  have z := (cutoff_log rate).le
  obtain ⟨⟨un,uf⟩,uh,uz⟩ := (by simpa only [W,max_le_iff] using z :
    (2 ≤ logInv n p ∧ 192*F ≤ logInv n p) ∧ H/c₀^2 ≤ logInv n p ∧ Z ≤ logInv n p)
  have ud : logInv n p ≤ Dsize n p := by linarith [ (log_dim_room (n:=n) (p:=p)).2 ]
  obtain ⟨ne,_,kl,eu⟩ := small_order un ku
  exact ⟨ne,kl,by rw [mul_comm];exact (div_le_iff₀ (by positivity)).mp (uh.trans ud),
    uz.trans ud,cost_three mn kp an kp' eu hf fc fa (order_cost un (by linarith) uf ku)⟩

end Cubic
end Uniform
end HD44.Six
