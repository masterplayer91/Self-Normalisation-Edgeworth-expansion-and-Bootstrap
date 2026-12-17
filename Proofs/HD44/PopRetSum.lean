import HD44.PopRetProduct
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

def changeBy (n : ℕ) (F : Fin p → Cubic p) (X : Rows m p) (j : Fin p) (r : Fin (F j).count) :=
  ∑ i,(F j).row n r (X i)

theorem triple_sum (f g h : Fin m → ℝ) :
    ∑ i : Triple m, f i.1*g i.2.1*h i.2.2 =
      (∑ i,f i)*(∑ i,g i)*(∑ i,h i) := by
  simp only [Triple,Fintype.sum_prod_type,←mul_sum,←sum_mul]

theorem tri_sum (F : Fin p → Cubic p) (z : Vec p)
    (f g h : Fin m → ∀ j, Fin (F j).count → ℝ) :
    (∑ i : Triple m,tri F z (f i.1) (g i.2.1) (h i.2.2)) =
    ∑ j,z j*(∑ r,(F j).w r*((∑ i,f i j r)*(∑ i,g i j r)*(∑ i,h i j r))) := by
  unfold tri
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro r _
  rw [←mul_sum,triple_sum (fun i => f i j r) (fun i => g i j r) (fun i => h i j r)]

theorem blend_sum (ine : I.Nonempty) (rx : ∀ i,X i ∈ retained n F I J)
    (V : ∀ j,Fin (F j).count → ℝ) (r : ℝ) (j) (l) :
    (∑ i,blend n F V I J r (moveCost n p I.card m) (X i) j l) =
      m*(r*V j l+changeBy n F X j l) := by
  have ap := scale_pos (n:=n) ine
  simp only [blend,moveCost,unitRow,Set.indicator_of_mem (rx _),mul_assoc,
    mul_div_cancel₀ _ ap.ne',sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←mul_sum,changeBy]
  ring

theorem scaled_sum (ine : I.Nonempty) (rx : ∀ i,X i ∈ retained n F I J)
    (V : ∀ j,Fin (F j).count → ℝ) (j) (l) :
    moveCost n p I.card m * (∑ i,blend n F V I J 0 1 (X i) j l) =
      m*changeBy n F X j l := by
  have h := blend_sum ine rx V 0 j l
  simp only [blend,zero_mul,zero_add,←mul_sum] at h
  simpa only [blend,zero_mul,zero_add,one_mul] using h

def cubicPart (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ) (z : Vec p) :=
  ∑ j,z j*(∑ r,(F j).w r * V j r^3)

def after (n : ℕ) (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ) (X : Rows m p) :=
  fun j r => V j r + changeBy n F X j r

def firstOrder (n : ℕ) (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ)
    (z : Vec p) (X : Rows m p) :=
  ∑ j,z j*(∑ r,(F j).w r * (3*V j r^2*changeBy n F X j r))

theorem real_total (ine : I.Nonempty) (rx : ∀ i,X i ∈ retained n F I J)
    (V : ∀ j, Fin (F j).count → ℝ) (z : Vec p) :
    (∑ i : Triple m,rTri n F V I J (moveCost n p I.card m) z (X i.1) (X i.2.1) (X i.2.2)) =
      (m:ℝ)^3 * cubicPart F (after n F V X) z := by
  let f (i) := blend n F V I J 1 (moveCost n p I.card m) (X i)
  rw [show (∑ i : Triple m,rTri n F V I J (moveCost n p I.card m) z (X i.1) (X i.2.1) (X i.2.2)) = _
    from tri_sum F z f f f]
  unfold cubicPart
  simp only [f,blend_sum ine rx,one_mul,after,mul_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  ring

theorem imag_total (ine : I.Nonempty) (rx : ∀ i,X i ∈ retained n F I J)
    (V : ∀ j, Fin (F j).count → ℝ) (z : Vec p) :
    (moveCost n p I.card m)^2 *
    (∑ i : Triple m,zTri n F V I J (moveCost n p I.card m) z (X i.1) (X i.2.1) (X i.2.2)) =
    (m:ℝ)^3 * (cubicPart F (after n F V X) z - cubicPart F V z - firstOrder n F V z X) := by
  let f (i) := blend n F V I J 3 (moveCost n p I.card m) (X i)
  let g (i) := blend n F V I J 0 1 (X i)
  rw [show (∑ i : Triple m,zTri n F V I J (moveCost n p I.card m) z (X i.1) (X i.2.1) (X i.2.2)) = _
    from tri_sum F z f g g]
  unfold cubicPart firstOrder
  simp only [f,blend_sum ine rx,after,←sum_sub_distrib,mul_sub]
  simp only [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  simp only [←mul_sum]
  have eq : moveCost n p I.card m*(∑ i,g i j l) = m*changeBy n F X j l :=
    scaled_sum ine rx V j l
  calc
    _ = (moveCost n p I.card m*(∑ i,g i j l))^2 *
      (z j * (F j).w l * (m*(3*V j l+changeBy n F X j l))) := by ring
    _ = _ := by rw [eq];ring

end Osc.Retain
end HD44.Six
