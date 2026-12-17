import HD44.MarkLFFace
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

open Counts.SparseRank (fitLinear)

variable {c₀ g τ : ℝ}

variable {N : ℕ} {q : ι → ℕ} {w : Vec n}

theorem face_mass (a : Fin p → ι → ℝ) (cn : 0 ≤ C) (hn : 0 ≤ H)
    (ln : 0 ≤ L) (ht : On θ I) (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (hd : On d I) (unit : ∑ j,d j^2 = 1) (yp : 0 ≤ y)
    (yb : y ≤ H*√(I.card:ℝ)*√(Dsize n p))
    (ca : ∀ j, ∑ i,|a j i| ≤ C) :
    ∑ i,‖faceCoef n a θ d y i‖ ≤ C*(L+1+H)*I.card := by
  have dx := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have xp := Real.sqrt_pos.mpr dx
  let x := √(Dsize n p)
  have bound (i) : ‖faceCoef n a θ d y i‖ ≤
      |contract a θ 1 x i| + |contract a d y x i| := by
    unfold faceCoef Uniform.Cubic.pair
    refine (norm_add_le ..).trans_eq ?_
    simp [x]
  refine (sum_le_sum (fun i _ => bound i)).trans ?_
  rw [sum_add_distrib]
  apply le_of_mul_le_mul_right _ xp
  rw [add_mul]
  have ta := (contract_le ca zero_le_one xp θ).trans
    (mul_le_mul_of_nonneg_left (l1_tilt ht tp ln) (by positivity))
  have da := (contract_le ca yp xp d).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left yb cn) (l1_dir hd unit)
      (sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  refine (add_le_add ta da).trans_eq ?_
  have sq := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) I.card)
  linarith only [congrArg (fun z => C*H*√(Dsize n p)*z) sq]

theorem face_incidence (a : Fin p → ι → ℝ) (cn : 0 ≤ C) (hn : 0 ≤ H)
    (ln : 0 ≤ L) (ht : On θ I) (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (hd : On d I) (unit : ∑ j,d j^2 = 1) (yp : 0 ≤ y)
    (yb : y ≤ H*√(I.card:ℝ)*√(Dsize n p)) (v : ι → ℝ)
    (vp : ∀ i,0 ≤ v i) (ca : ∀ j, ∑ i,|a j i| * v i ≤ C) :
    ∑ i,‖faceCoef n a θ d y i‖ * v i ≤ C*(L+1+H)*I.card := by
  let b := fun j i => a j i*v i
  have cb (j) : ∑ i,|b j i| ≤ C := by
    simp only [b,abs_mul,abs_of_nonneg (vp _)]
    exact ca j
  refine le_trans ?_ (face_mass b cn hn ln ht tp hd unit yp yb cb)
  apply sum_le_sum
  intro i _
  have eq : faceCoef n b θ d y i = faceCoef n a θ d y i * v i := by
    simp only [faceCoef,Uniform.Cubic.pair,contract,b,←mul_assoc,←sum_mul]
    push_cast;ring
  rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (vp _)]

end HD44.Six.MarkLF
