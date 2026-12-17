import HD44.AbsorbRegions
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

variable {G c₀ H₁ U : ℝ} {θ : Vec p}

/-- High-frequency estimate under the original, untilted law for a cubic in
the actual centered scatter slots. K = sqrt(card I), x = sqrt(D), y is the
frequency norm. Both contractions may have arbitrary repeated labels. -/
theorem fitted_high_frequency {hw : Weight ν} (hv : ν = W₁ ∨ ν = W₂)
    (gap : Gap ν hw c)
    (reg : Regular P M Y) (law : spectralBounds P κ U) (ne : 2 ≤ n)
    (cn : 0 < C) (cp : 0 < c₀) (hp : 0 < H) (rn : 0 ≤ R)
    (hd : On d I) (unit : ∑ j,d j^2 = 1) (ht : On θ I)
    (kp : 1 ≤ K) (xp : 0 < x) (eq : x^2 = Dsize n p)
    (kh : (I.card:ℝ) = K^2) (ks : K^2 ≤ Dsize n p)
    (lo : c₀*K*x^3 ≤ y) (hi : y*K^198*x^9 ≤ H₁*(n:ℝ)^2)
    (h1 : H ≤ c₀^2*x^2) (h2 : H*K^6*(x^2)^2 ≤ n)
    (room : ((I.card:ℝ)+1)*coreBound n p M * I.card ≤ mu n p * (κ/2*n))
    (bu : 1 ≤ B) (fund : 4*(4+2*M) ≤ κ*B)
    (big : 4*log 4 ≤ (κ/2)*H/(2*B)*(K^2*Dsize n p))
    (imag : (∑ j,|t j|)*x ≤ C*y*K)
    (real : (∑ j,|r j|)*(51+256)^3 ≤ R*K^2)
    (tilt : (U+1)*(∑ j, θ j^2) ≤ L*(K^2*Dsize n p))
    (sc : mu n p * (coreBound n p M + rateC G L R*(K^2*Dsize n p)) ≤ 1)
    (chooseH : rateA G L + L + 1 ≤ c * ((κ/2)*H/(2*B)) / 4)
    (chooseD : intCost * (R + 4*((C*((51+128)+32)^3)*H^2*max (1/c₀^3) H₁)) ≤ Dsize n p)
    (l : Labels ι p) :
    ‖fourier Y l r t (frequency Y d y) (frequency Y θ 1) ν‖ ≤ exp (-G*(K^2*Dsize n p)) := by
  have kpos : 0 < K := by linarith
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have yp : 0 < y := (show 0 < c₀*K*x^3 by positivity).trans_le lo
  have dim : Dsize n p ≤ K^2*Dsize n p := le_mul_of_one_le_left dp.le (one_le_pow₀ kp)
  have eng := (freq_energy reg law ht (kh.trans_le ks)).trans tilt
  have cash := real.trans (le_mul_of_one_le_right (by positivity : 0 ≤ R*K^2)
    (size_lb (n:=n) (p:=p)))
  rw [mul_assoc R] at cash
  refine decay_to_transform (hw:=hw) hv reg dim eng cash sc ?_
  let s := max (H*K^2*x^2/y^2) (H*K^6*x^2/(n:ℝ))
  let q := min (y^2/n) (1/K^4)
  have sp : 0 < s := by unfold s;positivity
  have sq : s*Dsize n p^2 ≤ Dsize n p := by
    have h := sampling_cap kpos hp xp np cp lo h1 h2
    change s * (x^2)^2 ≤ x^2 at h
    rwa [eq] at h
  have su : s ≤ 1 := by
    apply le_of_mul_le_mul_right _ dp
    refine le_trans ?_ (sq.trans_eq (one_mul _).symm)
    exact mul_le_mul_of_nonneg_left (by nlinarith [size_lb (n:=n) (p:=p)]) sp.le
  have gain : s*(n*q) = H*(K^2*Dsize n p) := by
    refine (real_gain kpos hp xp np yp).trans ?_
    rw [eq]
  have qn : 0 ≤ q := by unfold q;positivity
  have qf : q ≤ y^2/n := min_le_left ..
  have qr : q*K^4 ≤ 1 := (le_div_iff₀ (by positivity : 0 < K^4)).mp (min_le_right ..)
  have four := fourth_direction reg hd unit
  rw [kh] at four
  have bound : ∑ i,project (retained Y I) d i ^ 4 ≤ (κ/2)*n*(B*K^4)/2 := by
    refine four.trans ?_
    linarith only [mul_le_mul_of_nonneg_right fund (show 0 ≤ n*K^4 by positivity)]
  have bill : (∑ j,|r j|)*(51+128+16*8)^3 ≤ R*K^2 := by norm_num at real ⊢;exact real
  exact fitted_decay hv gap ne reg.energy l cn cp kp xp eq lo hi rfl sp su sq log_dim
    (by positivity) qn qf qr bu (freq_project reg hd y)
    (second_direction reg law hd unit room) bound gain big (by norm_num) imag bill eng
    chooseH chooseD

end Cubic
end Uniform
end HD44.Six
