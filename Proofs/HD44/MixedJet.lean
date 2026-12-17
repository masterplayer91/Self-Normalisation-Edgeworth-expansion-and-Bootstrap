import HD44.JetBase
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

theorem Span.origin {U : Set (Vec p)} (sub : E ⊆ U) (cert : Span E B k f A) (ra : 1 ≤ r) (cn : 0 ≤ C)
    (mass : exp (-(C*r^2))/4 ≤ (freq p).real U) (km : k ≤ m) :
    |f 0| ≤ A*(boundJet m r C B * (freq p).real U) := by
  have rn : 0 ≤ r := by linarith
  induction cert with
  | atom s => rw [one_mul];exact raw_origin sub ra cn s km mass
  | pad s ih => exact ih (Nat.le_trans (Nat.le_succ _) km)
  | add s t ih ik =>
    rw [add_mul];exact (abs_add_le _ _).trans (add_le_add (ih km) (ik km))
  | mul c s ih =>
    rw [abs_mul,mul_assoc];exact mul_le_mul_of_nonneg_left (ih km) (abs_nonneg _)
  | lin g u s ih =>
    have eq : dot g 0 = 0 := by simp [dot]
    dsimp only
    rw [eq,zero_mul,abs_zero]
    exact mul_nonneg s.nn (mul_nonneg (by unfold boundJet;positivity) measureReal_nonneg)

def mixed (f : Vec p → ℝ) : List (Vec p) → Vec p → ℝ
| [] => f
| h::hs => slope h (mixed f hs)

def weightJet (B : ℝ) : ℕ → ℝ
| 0 => 1
| n+1 => stepCost B n * weightJet B n

def translate (E : Set (Vec p)) (z : Vec p) := (freq p).real {x | z+x ∈ E}

theorem certificate (me : MeasurableSet E) (s : Safe B us) :
    ∃ A, Span E B us.length (mixed (translate E) us) A ∧ A ≤ weightJet B us.length := by
  induction us with
  | nil =>
    have e : translate E = rawJet E [] := funext fun z => (base_jet me z).symm
    rw [e];exact ⟨1,Span.atom (by simp [Safe]),le_rfl⟩
  | cons h us ih =>
    have hs := s h (by simp)
    have bn := (dot_nn h).trans hs
    obtain ⟨A,a,c⟩ := ih (fun v hv => s v (by simp [hv]))
    obtain ⟨V,pv,cv⟩ := (certified a hs).2
    refine ⟨V,pv,cv.trans (mul_le_mul_of_nonneg_left c ?_)⟩
    unfold stepCost;positivity

/-- In particular every successive derivative used by mixed exists. -/
theorem derivative (me : MeasurableSet E) (s : Safe B (h::us)) (z : Vec p) :
    HasDerivAt (fun t : ℝ => mixed (translate E) us (z+t • h))
      (mixed (translate E) (h::us) z) 0 := by
  obtain ⟨_,a,_⟩ := certificate (us:=us) (B:=B) me fun v hv => s v (by simp [hv])
  exact (certified a (s h (by simp))).1 z

theorem mixed_sub_estimate {U : Set (Vec p)} (sub : E ⊆ U) (me : MeasurableSet E) (s : Safe B us) (ra : 1 ≤ r) (cn : 0 ≤ C)
    (mass : exp (-(C*r^2))/4 ≤ (freq p).real U) :
    |mixed (translate E) us 0| ≤
    weightJet B us.length * boundJet us.length r C B * (freq p).real U := by
  obtain ⟨A,a,c⟩ := certificate me s
  have rn : 0 ≤ r := by linarith
  rw [mul_assoc]
  exact (a.origin sub ra cn mass le_rfl).trans (mul_le_mul_of_nonneg_right c
    (mul_nonneg (by unfold boundJet;positivity) measureReal_nonneg))

theorem weight_nn (bn : 0 ≤ B) (m : ℕ) : 0 ≤ weightJet B m := by
  induction m with
  | zero => exact zero_le_one
  | succ n ih => rw [weightJet,stepCost];positivity

def mixedCost (m : ℕ) (C B : ℝ) :=
  weightJet B m * (m.factorial * (exp 1 + m*(exp (C+2*B)+8)))

theorem cost_nn (bn : 0 ≤ B) (m : ℕ) (C : ℝ) : 0 ≤ mixedCost m C B := by
  have := weight_nn bn m; unfold mixedCost;positivity

theorem mixed_orthant (std : standardRows P) (sp : spectralBounds P κ K)
    (kp : 0 < κ) (fac : Factor P F) (loc : Location n p q T)
    (σ : Vec p) (sg : ∀ j ∈ I, |σ j| = 1) (ni : I.Nonempty) (s : Safe B us) :
    |mixed (translate (orthant F q I σ)) us 0| ≤
    mixedCost us.length (massCost T κ) B * √((I.card:ℝ)*Dsize n p)^us.length *
      (freq p).real (orthant F q I σ) := by
  have ci : 1 ≤ (I.card:ℝ) := by exact_mod_cast ni.card_pos
  have z := one_le_mul_of_one_le_of_one_le ci (size_lb (n:=n) (p:=p))
  have u := mass_lower std sp kp fac loc σ sg
  have cn := massCost_nn (zero_le_one.trans loc.Ap) kp.le
  refine (mixed_sub_estimate (Set.Subset.refl _) (orthant_meas _ _ _ _) s (one_le_sqrt.mpr z) cn ?_).trans_eq ?_
  · rw [sq_sqrt (zero_le_one.trans z)];exact u
  · unfold mixedCost boundJet;ring

end Counts
end HD44.Six
