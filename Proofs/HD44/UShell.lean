import HD44.UChangeScore
import HD44.UJoin
import HD44.UPrice
import HD44.UWaveTransfer
import HD44.ULength
import HD44.UTail
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

open Uniform.Cubic (On dir_l1_general)
variable {y z θ : Vec p} {I : Finset (Fin p)}
  {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}

variable {s : Vec p}

open Counts.SparseRank (order)
open Wild45 (setAt)
variable {X : Rows m p} {R₀ : ℝ} {r₀ : Fin p → ℝ}

variable {S N B₀ : ℝ} {Y : Correction.Faces n p}

def region (n : ℕ) (F : Fin p → Cubic p) (R : ℝ) :=
  fullBase n F (fun j => (F j).shift) R n

theorem original_transfer
    (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M)
    (norm : ∀ j,(F j).Normalized n P A) (sc : ∀ j,(F j).Scale n P j B₀)
    (hf : ∀ j,Y j = (F j).face)
    (rn : 0 ≤ R) (sn : 0 ≤ S) (jp : 0 < J) (ln : 0 ≤ L)
    (ine : I.Nonempty) (ht : On θ I) (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (hd : On r₀ I) (tr : ∑ j,r₀ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (ss : ∀ j,|s j| = 1) (dt : ∀ j, θ j = s j * r₀ j)
    (hz : On z I) (unorm : ∑ j, z j^2 = 1)
    (top : (∫ x,exp (2*score n θ x) ∂(P:Measure (Vec p)))^n ≤ exp (N*I.card*Dsize n p))
    (low : exp (-(N*I.card*Dsize n p)) ≤ Z (P:Measure (Vec p)) (score n θ)^n)
    (upper : Z (P:Measure (Vec p)) (score n θ)^n ≤ exp (N*I.card*Dsize n p))
    (rare : (sample P n).real (region n F R)ᶜ ≤ exp (-(3*N+2*U)*((I.card:ℝ)*Dsize n p)))
    (sh : Shell P n F I J θ (R+S) c H L U C)
    (cl : 16*U ≤ C) (ae : G+N+6 ≤ U)
    (rate : goalRate n p < (exp ((L+1)*(3*major A (R+S) J)) ^ 2)⁻¹)
    (lo : c*√(I.card:ℝ)*(√(Dsize n p))^3 ≤ |t|)
    (hi : |t| * (√(I.card:ℝ))^7*(√(Dsize n p))^9 ≤ H*(n:ℝ)^2)
    (hp : 0 < length n p I.card C t)
    (au : moveCost n p I.card (length n p I.card C t) ≤ 1)
    (un : 0 ≤ u) (us : u ≤ Dsize n p^2) (uc : u*B₀ ≤ logInv n p * Dsize n p)
    (edge : exp ((A+1)*Dsize n p + length n p I.card C t*mgfBill n p u L B₀-u*S)
      ≤ exp (-U*((I.card:ℝ)*Dsize n p)))
    (size : (I.card:ℝ) ≤ Dsize n p) (es : L*eps n p ≤ 1/64) (eu : eps n p ≤ 1)
    (bd : ∀ x,|score n θ x| ≤ logInv n p) :
    ‖∫ X in region n F R,popWave Y (fun j => (F j).const) s r₀ z t X ∂sample P n‖ ≤
      exp (-G*((I.card:ℝ)*Dsize n p)) := by
  obtain ⟨prob,bad,nz,W,eq,dec⟩ := sh
  let Q : RowLaw p := ⟨(P:Measure (Vec p)).tilted (score n θ),prob⟩
  have tilt : (Q:Measure (Vec p)) = (P:Measure (Vec p)).tilted (score n θ) := rfl
  obtain ⟨hn,plen,reg⟩ := dec t lo hi
  have mp : MeasurableSet (region n F R) := fullBase_meas ..
  have rp := transfer_score (G:=U) tilt top low (D:=(region n F R)ᶜ)
    (by simpa only [mul_assoc,neg_mul] using rare)
  have h := joined_transfer (V:=fun j => (F j).shift) (s:=s) (z:=z) (t:=t)
    (G:=U) hp (by omega) rn sn jp ln norm sc std mom ht tp size bd es eu un us uc hd tr
    ine au Q W tilt rfl nz bad eq (fun m hm hi V hV => reg m hm hi V hV s r₀ z ss hd hz unorm tr)
  rw [popWave_transfer tilt mp hf dt z t]
  have zn := (exp_pos _).le.trans low
  have kx := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast ine.card_pos : 1 ≤ (I.card:ℝ)) (size_lb (n:=n) (p:=p))
  refine (mul_le_mul_of_nonneg_left h zn).trans
    (price_five (C:=N) kx zn (by rwa [←mul_assoc]) (chart_envelope n p I.card rate)
      (exp_pos _).le ae (preliminary cl plen) edge ?_)
  simpa only [mul_assoc,neg_mul] using rp

end Osc.Retain
end HD44.Six
