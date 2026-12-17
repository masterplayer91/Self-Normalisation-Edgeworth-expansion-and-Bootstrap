import HD44.MomentCap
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

namespace SparseRank
variable {Y : Rows n p}

set_option linter.unusedSectionVars false

open Correction
def fourLabels (js : Fin 4 → I) : Term p :=
  .single (js 0) (js 1) (js 2) (js 3)
def sixLabels (js : Fin 6 → I) : Term p :=
  .paired (js 0) (js 1) (js 2) (js 3) (js 4) (js 5)

theorem four_sub (js : Fin 4 → I) (i : Fin 4) : labels (fourLabels js) i ∈ I := by
  fin_cases i <;> simp [fourLabels,labels]
theorem six_sub (js : Fin 6 → I) (i : Fin 4) : labels (sixLabels js) i ∈ I := by
  fin_cases i <;> simp [sixLabels,labels]

def meanMass (Y : Rows n p) (G : Mat p) (I : Finset (Fin p))
    (u : ℝ) (terms : (Fin m → I) → Term p) :=
  (∑ σ : I → Bool, ∑ js : Fin m → I,
    |mixed (normalMass G I σ (marginAt (trim Y) u)) ((labelsOf I js).map basis) 0 *
      value Y (terms js)|) / (√(Dsize n p))^m

def massBound (m : ℕ) (Y : Rows n p) (F : Mat p) (q M T κ : ℝ) (I : Finset (Fin p)) :=
  amplitude M * blockScale Y I * blockPrice m T κ * cover (table F q) (base M T κ) I

theorem channel_bound (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (r : Regime n p M κ)
    (design : Mill.design P M Y) (ne : I.Nonempty)
    (sys : System F Q I (Dsize n p) (radius M) κ) (qu : q ≤ u)
    (terms : (Fin m → I) → Term p) (sub : ∀ js l, labels (terms js) l ∈ I) :
    meanMass Y sys.G I u terms ≤ massBound m Y F q M T κ I := by
  have cl := close_trimmed r.small design mn (by norm_num : (1:ℝ) ≤ 4)
  have en := Correction.from_design law.std mn design r.small (r.cap.trans (by norm_num))
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have h := one_block kp law fac loc ne (exp_nonneg 4) sys (fun _ => marginAt (trim Y) u)
    (fun _ j _ => margin_lower law.std cl r loc qu j) m
  have an : 0 ≤ amplitude M := by unfold amplitude;linarith
  have sn : 0 ≤ blockScale Y I :=
    le_min zero_le_one (sum_nonneg fun j _ => sqrt_nonneg _)
  rw [meanMass,div_le_iff₀ (by positivity)]
  have d := mul_le_mul_of_nonneg_left h (mul_nonneg an sn)
  refine le_trans ?_ (d.trans_eq (by unfold massBound base;ring))
  rw [mul_sum]
  apply sum_le_sum
  intro σ _
  rw [mul_sum]
  apply sum_le_sum
  intro js _
  rw [abs_mul,mul_comm]
  exact mul_le_mul (scaled_amplitude mn r design en _ (sub js))
    (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Real.one_le_exp (by norm_num))))
    (abs_nonneg _) (mul_nonneg an sn)

/-- Unconditional bounds for the pure mean parts of both contractions.
One Gaussian factor serves both orders. No estimate for a random
bootstrap probability is used in this theorem. -/
theorem mean_channels (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (design : Mill.design P M Y) (pa : padded η a) (ne : I.Nonempty)
    (hi : I.card ≤ order n p) :
    let u := cut n (trim Y) q a
    ∃ G : Mat p,
      (∀ i ∈ I, ∀ j ∈ I, (G * G.transpose) i j = gram (trim Y) i j / n) ∧
      meanMass Y G I u fourLabels ≤ massBound 4 Y F q M T κ I ∧
      meanMass Y G I u sixLabels ≤ massBound 6 Y F q M T κ I := by
  have r := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed r.small design mn (by norm_num : (1:ℝ) ≤ 4)
  have qu := ((uniform_control mn ep kp ku law loc lo rs cl).cut_spec pa).1
  obtain ⟨sys⟩ := system_exists kp law fac ne (scatter_chart mn r cl hi) r.patchable
  refine ⟨sys.G,?_,channel_bound mn kp law fac loc r design ne sys qu _ four_sub,
    channel_bound mn kp law fac loc r design ne sys qu _ six_sub⟩
  intro i hii j hj
  rw [sys.cov]
  exact if_pos ⟨hii,hj⟩

end SparseRank
end Counts
end HD44.Six
