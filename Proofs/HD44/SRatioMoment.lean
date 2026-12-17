import HD44.RMomentScale
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Canon
open OrdinaryWildThreeHalves (Vec)
open Counts Counts.SparseRank
open Winner (dot freq)
open Steps
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {p n m k : ℕ} [NeZero n] [NeZero m] {I : Finset (Fin p)} {b l c B H A L q : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f g : V → ℝ} {x : V} {vs : List V} {S₀ : Set (Vec n)} {U : Fin p → Vec n}

open Tilt.Jet (momentExponent rescaled_exp)
variable {S : Set (Vec m)} {h : Vec m}

/-- Reuse the threshold-scaled exponential moment to pay for order twenty. -/
theorem moment_restricted (cp : 0 < c) (cq : c ≤ q) (bn : 0 ≤ B) (ln : 0 ≤ L)
    (base : exp (-(L*k)*(1+q^2)) ≤ (freq m).real S)
    (hh : dot h h ≤ B*k/q^2) :
    IntegrableOn (fun x => |dot h x|^20) S (freq m) ∧
    (∫ x in S,|dot h x|^20 ∂freq m) ≤
      (Nat.factorial 20:ℝ)*((exp (momentExponent c B L))^k+8)*(freq m).real S := by
  obtain ⟨ih,bh⟩ := rescaled_exp cp cq bn ln base hh
  let c₂₀ := (Nat.factorial 20:ℝ)
  have pos : 0 < c₂₀ := by unfold c₂₀; positivity
  have b (x : Vec m) : |dot h x|^20 ≤ c₂₀ * exp |dot h x| := by
    rw [mul_comm,←div_le_iff₀ pos]
    exact pow_div_factorial_le_exp _ (abs_nonneg _) _
  have im := ih.const_mul c₂₀
  have i : IntegrableOn (fun x => |dot h x|^20) S (freq m) := by
    refine im.mono' (Measurable.aestronglyMeasurable (by unfold dot;fun_prop)) (ae_of_all _ fun x => ?_)
    simpa only [Real.norm_eq_abs,abs_pow,abs_abs] using b x
  refine ⟨i,(integral_mono i im b).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left bh pos.le

def momentCost (c B L : ℝ) :=
  (1 + 9 * (Nat.factorial 20:ℝ)) * (1 + exp (momentExponent c B L))

theorem momentCost_one (c B L : ℝ) : 1 ≤ momentCost c B L :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (exp_pos _).le)

lemma moment_factor (c B L : ℝ) (kp : 1 ≤ k) :
    (Nat.factorial 20:ℝ)*((exp (momentExponent c B L))^k+8)
    ≤ momentCost c B L ^ k := by
  let f := (Nat.factorial 20:ℝ)
  let v := exp (momentExponent c B L)
  have fn : 0 ≤ f := by unfold f; positivity
  have vn : 0 ≤ v := (exp_pos _).le
  have b : v^k ≤ (1+v)^k := pow_le_pow_left₀ vn (le_add_of_nonneg_left zero_le_one) k
  have g : 1 ≤ (1+v)^k := one_le_pow₀ (le_add_of_nonneg_right vn)
  have t : 1 ≤ 1 + 9*f := le_add_of_nonneg_right (by positivity)
  unfold momentCost
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_self_pow₀ t (by omega)) (zero_le_one.trans g))
  change f*(v^k+8) ≤ (1+9*f)*(1+v)^k
  linarith only [mul_le_mul_of_nonneg_left b fn,le_mul_of_one_le_right fn g,zero_le_one.trans g]

def envelopeSum (I : Finset (Fin p)) (U : Fin p → Vec n) (z : Vec n) :=
  1 + ∑ i ∈ I,|dot (U i) z|^20

def envelopeRoot (I : Finset (Fin p)) (U : Fin p → Vec n) (z : Vec n) :=
  envelopeSum I U z ^ ((20:ℝ)⁻¹)

theorem envelope_root (I : Finset (Fin p)) (U : Fin p → Vec n) (z : Vec n) :
    1 ≤ envelopeRoot I U z ∧ (∀ i ∈ I,|dot (U i) z| ≤ envelopeRoot I U z) ∧
    envelopeRoot I U z ^ 20 = envelopeSum I U z := by
  have o : 1 ≤ envelopeSum I U z := le_add_of_nonneg_right (by positivity)
  have r : 1 ≤ envelopeRoot I U z := Real.one_le_rpow o (by norm_num)
  have e : envelopeRoot I U z ^ 20 = envelopeSum I U z := by
    rw [envelopeRoot,←Real.rpow_mul_natCast (zero_le_one.trans o)]
    norm_num
  refine ⟨r,?_,e⟩
  intro i hi
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (zero_le_one.trans r) (by decide : (20:ℕ) ≠ 0)).mp
  rw [e]
  exact (single_le_sum (f:=fun j => |dot (U j) z|^20) (fun _ _ => by positivity) hi).trans
    (le_add_of_nonneg_left zero_le_one)

theorem envelope_sum (cp : 0 < c) (cq : c ≤ q) (ne : I.Nonempty) (bn : 0 ≤ b) (ln : 0 ≤ l)
    (base : exp (-(l*I.card)*(1+q^2)) ≤ (freq n).real S₀)
    (size : ∀ i ∈ I,dot (U i) (U i) ≤ b/q^2) :
    IntegrableOn (envelopeSum I U) S₀ (freq n) ∧
    (∫ z in S₀,envelopeSum I U z ∂freq n) ≤
      (exp 1 * momentCost c b l)^I.card * (freq n).real S₀ := by
  have kp : 1 ≤ I.card := card_pos.mpr ne
  have kr : (1:ℝ) ≤ I.card := by exact_mod_cast kp
  have hi (i) (h : i ∈ I) := moment_restricted cp cq bn ln base
    ((size i h).trans (div_le_div_of_nonneg_right (le_mul_of_one_le_right bn kr) (sq_nonneg _)))
  have hs := integrable_finset_sum I (fun i h => (hi i h).1)
  have hc : Integrable (fun _ => (1:ℝ)) ((freq n).restrict S₀) := integrable_const _
  have sn : 0 ≤ (freq n).real S₀ := measureReal_nonneg
  let P := momentCost c b l ^ I.card
  have po : 1 ≤ P := one_le_pow₀ (momentCost_one ..)
  have hsum : (∫ z in S₀,∑ i ∈ I, |dot (U i) z|^20 ∂freq n) ≤
      I.card * (P * (freq n).real S₀) := by
    rw [integral_finset_sum _ (fun i h => (hi i h).1)]
    have a := moment_factor c b l kp
    exact (sum_le_sum fun i h => (hi i h).2.trans (mul_le_mul_of_nonneg_right a sn)).trans_eq
      (by simp [P])
  refine ⟨hc.add hs,?_⟩
  unfold envelopeSum
  rw [integral_add hc hs,setIntegral_const,smul_eq_mul,mul_one,mul_pow,← Real.exp_nat_mul,mul_one]
  refine (add_le_add (le_mul_of_one_le_left sn po) hsum).trans ?_
  rw [← one_add_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp I.card])
    (mul_nonneg (zero_le_one.trans po) sn)


end HD44.Six.Osc.Cubic.Observed.Canon
