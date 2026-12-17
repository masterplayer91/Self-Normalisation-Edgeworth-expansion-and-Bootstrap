import HD44.SingleCutoff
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

variable {G c₀ H₁ U : ℝ}

def High (M κ C c₀ H₁ R L G τ : ℝ) (ν : ProbabilityMeasure ℝ) : Prop :=
  ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
  ∀ (P : RowLaw p) (U : ℝ) (Y : Rows n p), Regular P M Y → spectralBounds P κ U →
  ∀ (I : Finset (Fin p)), I.Nonempty → I.card ≤ order n p →
  ∀ (d θ : Vec p), On d I → ∑ j, d j^2 = 1 → On θ I →
    (U+1)*(∑ j, θ j^2) ≤ L*((I.card:ℝ)*Dsize n p) →
  ∀ y : ℝ, c₀*√(I.card:ℝ)*(√(Dsize n p))^3 ≤ y →
    y*(√(I.card:ℝ))^198*(√(Dsize n p))^9 ≤ H₁*(n:ℝ)^2 →
  ∀ (ι : Type) [Fintype ι] (l : Labels ι p) (r t : ι → ℝ),
    (∑ j,|t j|)*√(Dsize n p) ≤ C*y*√(I.card:ℝ) →
    (∑ j,|r j|)*(51+256)^3 ≤ R*I.card →
    ‖fourier Y l r t (frequency Y d y) (frequency Y θ 1) ν‖ ≤ exp (-G*((I.card:ℝ)*Dsize n p))

theorem constants (M G L : ℝ) (kp : 0 < κ) (cp : 0 < c) :
    ∃ B H : ℝ, 1 ≤ B ∧ 4*(4+2*M) ≤ κ*B ∧ 0 < H ∧
      4*log 4 ≤ (κ/2)*H/(2*B) ∧ rateA G L + L + 1 ≤ c*((κ/2)*H/(2*B))/4 := by
  let B := max 1 (4*(4+2*M)/κ)
  let J := max 1 (max (4*log 4) (4*(rateA G L + L + 1)/c))
  have bj : 1 ≤ B := le_max_left ..
  have ju : 1 ≤ J := le_max_left ..
  have jj : 4*log 4 ≤ J := (le_max_left ..).trans (le_max_right ..)
  have jc : 4*(rateA G L+L+1) ≤ J*c :=
    (div_le_iff₀ cp).mp ((le_max_right ..).trans (le_max_right ..))
  have bp : 0 < B := by linarith
  have jp : 0 < J := by linarith
  refine ⟨B,J*(2*B)/(κ/2),bj,?_,by positivity,?_⟩
  · rw [mul_comm κ]
    exact (div_le_iff₀ kp).mp (le_max_right ..)
  · rw [show κ/2 * (J*(2*B)/(κ/2)) / (2*B) = J by field_simp;ring]
    exact ⟨jj,by linarith⟩

theorem single_high (hv : ν = W₁ ∨ ν = W₂)
    (mn : 0 ≤ M) (kp : 0 < κ) (cn : 0 < C) (cp : 0 < c₀)
    (rn : 0 ≤ R) (ln : 0 ≤ L) (gn : 0 ≤ G) (H₁ : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ High M κ C c₀ H₁ R L G τ ν := by
  obtain ⟨hw,c,gap⟩ : ∃ hw : Weight ν, ∃ c, Gap ν hw c := by
    rcases hv with rfl|rfl
    · exact ⟨_,both_gaps.1⟩
    · exact ⟨_,both_gaps.2⟩
  obtain ⟨B,H,bu,fund,hp,lg,good⟩ := constants M G L kp gap.1
  let Z := intCost * (R + 4*((C*((51+128)+32)^3)*H^2*max (1/c₀^3) H₁))
  have an : 0 ≤ rateC G L R := by unfold rateC;positivity
  obtain ⟨τ,tp,h⟩ := one_cutoff mn kp an cp H Z
  refine ⟨τ,tp,?_⟩
  intro n p hn hp' rate P U Y reg law I ine io d θ hd unit ht tilt y lo hi ι inst l r t imag real
  have ku : 1 ≤ (I.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ine
  obtain ⟨ne,ks,h1,zd,h2,room,sc⟩ := h n p rate I.card ku io
  have dx := size_lb (n:=n) (p:=p)
  have xp := Real.sqrt_pos.mpr (zero_lt_one.trans_le dx)
  have kg := Real.one_le_sqrt.mpr ku
  have kh := Real.sq_sqrt (show 0 ≤ (I.card:ℝ) by positivity)
  have eq := Real.sq_sqrt (zero_le_one.trans dx)
  have big : 4*log 4 ≤ (κ/2)*H/(2*B)*((I.card:ℝ)*Dsize n p) :=
    lg.trans (le_mul_of_one_le_right (by
      have bp : 0 < B := by linarith
      positivity) (one_le_mul_of_one_le_of_one_le ku dx))
  have hh : H*(√(I.card:ℝ))^6*((√(Dsize n p))^2)^2 ≤ n := by
    rw [show (√(I.card:ℝ))^6 = ((√(I.card:ℝ))^2)^3 by ring,kh,eq]; exact h2
  have ret := fitted_high_frequency hv gap reg law ne cn cp hp rn hd unit ht kg xp eq kh.symm
    (kh.trans_le ks) lo hi (by rwa [eq]) hh room bu fund (by rwa [kh]) imag
    (by rwa [kh]) (by rwa [kh]) (by rwa [kh]) good zd l
  rwa [kh] at ret

/-- A common cutoff, chosen before the dimensions, design, tilt, frequency,
number of monomials or labels, for both concrete multiplier laws. -/
theorem uniform_high_frequency
    (mn : 0 ≤ M) (kp : 0 < κ) (cn : 0 < C) (cp : 0 < c₀)
    (rn : 0 ≤ R) (ln : 0 ≤ L) (gn : 0 ≤ G) (H₁ : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ ν, (ν = W₁ ∨ ν = W₂) → High M κ C c₀ H₁ R L G τ ν := by
  obtain ⟨a,ap,ha⟩ := single_high (ν:=W₁) (.inl rfl) mn kp cn cp rn ln gn H₁
  obtain ⟨b,bp,hb⟩ := single_high (ν:=W₂) (.inr rfl) mn kp cn cp rn ln gn H₁
  refine ⟨min a b,lt_min ap bp,?_⟩
  intro ν hv n p hn hp rate
  rcases hv with rfl|rfl
  · exact ha n p (lt_min_iff.mp rate).1
  · exact hb n p (lt_min_iff.mp rate).2

end Cubic
end Uniform
end HD44.Six
