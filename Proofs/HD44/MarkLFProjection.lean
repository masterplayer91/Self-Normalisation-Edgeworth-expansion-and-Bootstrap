import HD44.MarkLFTiltCost
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six.MarkLF
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
open scoped Classical
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B : ℝ} {P : RowLaw p}
variable {E Ω ι ι' : Type} [MeasurableSpace E] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

open Mill Uniform.Cubic
open Wild45 (W₁ W₂ Weight phase phi)
variable {ν : ProbabilityMeasure ℝ}

variable [Fintype ι] [Fintype ι']
variable {Z : Fin n → ℂ} {F : ι → Fin n → ℝ} {T : ι' → Fin n → ℝ}

open Correction
open Counts.SparseRank (noiseSlot order)
variable [NeZero n] [NeZero p] {Y : Rows n p} {I : Finset (Fin p)} {d θ : Vec p}
variable {m D y U G H : ℝ}
set_option linter.unusedSectionVars false

def phaseCoef (Y : Rows n p) (θ d : Vec p) (y : ℝ) (i : Fin n) :=
  Uniform.Cubic.pair (freq Y θ 1 i) (freq Y d y i)
theorem re_coef (Y : Rows n p) (θ d : Vec p) (y : ℝ) (i : Fin n) :
    (phaseCoef Y θ d y i).re = freq Y θ 1 i := by simp [phaseCoef,Uniform.Cubic.pair]
theorem im_coef (Y : Rows n p) (θ d : Vec p) (y : ℝ) (i : Fin n) :
    (phaseCoef Y θ d y i).im = freq Y d y i := by simp [phaseCoef,Uniform.Cubic.pair]

theorem clean_tilt (reg : Regular P M Y) (ht : On θ I) (ln : 0 ≤ L)
    (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (sm : (L+1)^2 * (I.card:ℝ)^2 * mu n p ≤ 1) {i : Fin n} (h : clean Y I i) :
    |freq Y θ 1 i| ≤ 1 := by
  have e : freq Y θ 1 i = smallAlpha Y θ i := by
    rw [freq,Uniform.Cubic.frequency,smallAlpha,project_on _ ht,project_on _ ht]
    congr 1
    apply sum_congr rfl
    intro j hj
    have a := h j hj
    simp [trim,tiny,core,not_lt.mpr a,not_lt.mpr (a.trans (core_le_cut reg.rs))]
  rw [e]
  refine (alpha_row Y ht ln tp i _ Hp.le (fun j _ => cap_core Hp.le (Y i j))).trans ?_
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,mul_pow,mul_pow,one_pow]
  have c := core_id (n:=n) (p:=p)
  linarith only [sm,congrArg (fun v => (L+1)^2*(I.card:ℝ)^2*mu n p*v) c]

theorem pay_row (reg : Regular P M Y) (ht : On θ I) (ln : 0 ≤ L)
    (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (sm : (L+1)^2 * (I.card:ℝ)^2 * mu n p ≤ 1) (cp : 0 < c)
    (hd : On d I) (y : ℝ) (i : Fin n) :
    c*min 1 (y^2/n*(project (Uniform.Cubic.retained Y I) d i)^2) ≤ loss c (phaseCoef Y θ d y i) := by
  rw [loss,re_coef,im_coef]
  split
  · exact mul_le_mul_of_nonneg_left (min_le_min le_rfl (freq_project reg hd y i)) cp.le
  · have q : ¬ clean Y I i := fun a => ‹¬ |freq Y θ 1 i| ≤ 1› (clean_tilt reg ht ln tp sm a)
    simp [project,Uniform.Cubic.retained,q]

theorem pay_all (reg : Regular P M Y) (law : spectralBounds P κ K)
    (ne : I.Nonempty) (ht : On θ I) (ln : 0 ≤ L)
    (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (sm : (L+1)^2 * (I.card:ℝ)^2 * mu n p ≤ 1) (cp : 0 < c)
    (hd : On d I) (unit : ∑ j,d j^2 = 1)
    (room : ((I.card:ℝ)+1) * coreBound n p M * I.card ≤ mu n p * (κ/2*n))
    (small : y^2 * (I.card:ℝ)^2 ≤ n) (bu : 1 ≤ B) (fund : 4*(4+2*M) ≤ κ*B) :
    c*κ/(4*B)*y^2 ≤ ∑ i,loss c (phaseCoef Y θ d y i) := by
  have kp : 0 < (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have sec := second_direction reg law hd unit room
  have four := (fourth_direction reg hd unit).trans
    (show (I.card:ℝ)^2*((4+2*M)*n) ≤ κ/2*n*(B*(I.card:ℝ)^2)/2 by
      linarith only [mul_le_mul_of_nonneg_right fund (show 0 ≤ n*(I.card:ℝ)^2 by positivity)])
  have cap : y^2/n*(I.card:ℝ)^2 ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ np,one_mul]
    exact small
  have a := Uniform.projected (by positivity : 0 ≤ y^2/n) (pow_pos kp 2) bu
    (by positivity) le_rfl cap _ _ (fun i => le_rfl) sec four
  have b := sum_le_sum (s:=univ) (fun i _ => pay_row reg ht ln tp sm cp hd y i)
  rw [←mul_sum] at b
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left a cp.le).trans b)
  apply le_of_eq
  have bp := zero_lt_one.trans_le bu
  field_simp
  ring

end HD44.Six.MarkLF
