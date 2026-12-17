import HD44.MarkLFCeiling
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.MarkLF
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Uniform.Cubic
open Wild45 (W₁ W₂ Weight phase phi)
open Correction
open Counts.SparseRank (noiseSlot order fitLinear)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {C G W M κ K L H c₀ g τ y : ℝ}
variable {P : RowLaw p} {θ d : Vec p} {I : Finset (Fin p)}
variable {ν : ProbabilityMeasure ℝ} {Y : Rows n p}
variable {ι : Type} [Fintype ι]


/-- Keep all degrees, including the empty product. Bounding each tail slot by
one eliminates the need for a distinguished fourth slot. -/
theorem noise_all (fitted : Fitted M κ K L H c₀ g τ)
    (rate : goalRate n p < τ) (hp : 1 ≤ H)
    (reg : Regular P M Y) (std : standardRows P) (law : spectralBounds P κ K)
    (hv : ν = W₁ ∨ ν = W₂)
    (ne : I.Nonempty) (io : I.card ≤ order n p) (ord : (I.card:ℝ)^3 * eps n p ≤ 1)
    (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (hd : On d I) (unit : ∑ j,d j^2 = 1)
    (lo : |y| ≤ c₀*√(I.card:ℝ)*(√(Dsize n p))^3)
    (j : ι → Fin p × Fin p)
    (len : (Fintype.card ι:ℝ) ≤ H*((I.card:ℝ)*Dsize n p)) :
    ‖∫ w,noiseBlock Y θ d y j w ∂sample ν n‖ ≤
      exp (quadratic Y θ/2 - g*y^2 + kPrice M L*I.card) *
      factorPrice H M K L ^ Fintype.card ι := by
  have ku : (1:ℝ) ≤ I.card := by exact_mod_cast ne.card_pos
  have ke := (mul_le_mul_of_nonneg_right (le_self_pow₀ ku (by decide : (3:ℕ) ≠ 0))
    (eps_pos (n:=n) (p:=p)).le).trans ord
  have bd (i : Fin p) : bigSquares Y i ≤ 1 := by
    have v := (radius_small reg i).trans reg.width
    have cn := zero_le_one.trans (cm reg.mn)
    exact (le_add_of_nonneg_left (mul_nonneg cn eps_pos.le)).trans v
  let u := quadratic Y θ/2 - g*y^2 + kPrice M L*I.card
  have a (S : Finset ι) :
      ‖∫ w,marked Y θ d y (choose j S) (choose j (univ \ S)) w ∂sample ν n‖ ≤
        exp u * ((exp (markPrice M K L)*H*1)^S.card * (exp 1*34*1)^(univ \ S).card) := by
    have le : (Fintype.card S:ℝ) ≤ H*((I.card:ℝ)*Dsize n p) := by
      rw [Fintype.card_coe]
      exact (Nat.cast_le.mpr (card_le_univ S)).trans len
    have h := fitted n p rate P Y std law reg.reg ν hv I ne io θ d ht tp hd unit y lo
      S ↥(univ \ S) le (choose j S) (choose j (univ \ S)) 1 zero_le_one
      (fun _ => bd _) (fun _ => bd _)
    rw [Fintype.card_coe,Fintype.card_coe,mul_assoc H] at h
    exact h.trans (mixed_power hp (mul_nonneg (Nat.cast_nonneg _) eps_pos.le) ke u _ _)
  simp_rw [all_splits]
  rw [integral_finset_sum _ (fun _ _ => marked_int hv _ _ _ _ _ _)]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun S _ => a S)).trans ?_)
  rw [power_sum,one_pow,mul_one]

theorem sum_all_words {w : ι → ℝ} {N : ℕ} (V : (l : ℕ) → (Fin l → ι) → ℂ)
    (wp : ∀ i,0 ≤ w i) (gp : 0 ≤ G) (cn : 0 ≤ C)
    (term : ∀ l < N, ∀ f, ‖V l f‖ ≤ G*C^l*(∏ i,w (f i))) :
    ‖∑ l ∈ range N,(∑ f,V l f)/(l.factorial:ℂ)‖ ≤ G*exp (C*∑ i,w i) := by
  have wn : 0 ≤ ∑ i,w i := sum_nonneg fun _ _ => wp _
  apply le_trans (norm_sum_le ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (mul_nonneg cn wn) N) gp)
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  rw [norm_div,Complex.norm_natCast,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sum_le ..).trans ((sum_le_sum (fun f _ => term l (mem_range.mp hl) f)).trans ?_)
  rw [←mul_sum,←Fintype.prod_sum (fun (_ : Fin l) i => w i),
    prod_const,card_univ,Fintype.card_fin,mul_pow,mul_assoc]

end HD44.Six.MarkLF
