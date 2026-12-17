import HD44.PerturbTail
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

theorem move_cost (me : MeasurableSet E) (ra : 1 ≤ r) (cn : 0 ≤ C)
    (hb : r*dot h h ≤ B)
    (mass : exp (-(C*r))/4 ≤ (freq p).real E) :
    translate E h ≤ (exp (C+2*B)+8)*(freq p).real E := by
  have rp : 0 < √r := by apply Real.sqrt_pos.mpr;linarith
  have u : dot (√r • h) (√r • h) ≤ B := by
    rw [dot_scale,←sq,sq_sqrt (zero_le_one.trans ra)];exact hb
  obtain ⟨i,g⟩ := relative_exp (one_le_sqrt.mpr ra) cn u
    (by rw [sq_sqrt (zero_le_one.trans ra)];exact mass :
      exp (-(C*(√r)^2))/4 ≤ (freq p).real E)
  rw [translate,translated_mass h E me]
  refine (integral_mono (like_int h).integrableOn i ?_).trans g
  intro x
  dsimp only
  rw [likelihood,dot_left,abs_mul,abs_of_pos rp,mul_div_cancel_left₀ _ rp.ne',exp_le_exp]
  linarith only [dot_nn h,le_abs_self (dot h x)]

theorem move_lift (sp : spectralBounds P κ K) (kp : 0 < κ) (fac : Factor P F)
    (σ : Vec p) (sg : ∀ j ∈ I, |σ j| = 1) (d : ℝ) :
    ∃ h, (∀ j ∈ I, σ j * F.mulVec h j = d/√(Dsize n p)) ∧
       Dsize n p * dot h h ≤ (d^2/κ)*I.card := by
  let y : Vec p := fun j => if j ∈ I then σ j*(d/√(Dsize n p)) else 0
  obtain ⟨v,ve,vu⟩ := lift sp kp fac y
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  refine ⟨v,?_,?_⟩
  · intro j hj
    rw [ve];dsimp only [y];rw [if_pos hj,←mul_assoc,←sq,←sq_abs,sg j hj,one_pow,one_mul]
  have eq : dot y y = (I.card:ℝ) * (d^2/Dsize n p) := by
    have e (j : Fin p) : y j*y j = if j ∈ I then d^2/Dsize n p else 0 := by
      by_cases hj : j ∈ I
      · simp only [y,if_pos hj,←sq,mul_pow,←sq_abs (σ j),sg j hj,one_pow,one_mul,
          div_pow,sq_sqrt dp.le]
      · simp [y,hj]
    simp [dot,e,sum_ite_mem]
  rw [eq,←mul_div_assoc,le_div_iff₀ dp] at vu
  rw [div_mul_eq_mul_div,le_div_iff₀ kp]
  linarith only [vu]

def growth (T κ d : ℝ) := exp (massCost T κ + 2*(d^2/κ))
theorem orthant_move (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T)
    (σ : Vec p) (sg : ∀ j ∈ I, |σ j| = 1) (d : ℝ) :
    ∃ h, (∀ j ∈ I, σ j * F.mulVec h j = d/√(Dsize n p)) ∧
      translate (orthant F q I σ) h ≤ (growth T κ d ^ I.card + 8) *
        (freq p).real (orthant F q I σ) := by
  obtain ⟨h,he,hu⟩ := move_lift (n:=n) law.spec kp fac σ sg d
  have cn := mul_nonneg (massCost_nn (zero_le_one.trans loc.Ap) kp.le) (Nat.cast_nonneg (α:=ℝ) I.card)
  have m := mass_lower law.std law.spec kp fac loc σ sg
  rw [←mul_assoc] at m
  refine ⟨h,he,(move_cost (orthant_meas _ _ _ _) size_lb cn hu m).trans_eq ?_⟩
  rw [growth,←exp_nat_mul];congr 3;ring

end Counts
end HD44.Six
