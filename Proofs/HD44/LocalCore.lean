import HD44.LocalLaws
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

open Correction
variable {V : ℝ} {e : Fin p → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {event : Set Ω} {target loss : ℝ}

open scoped symmDiff
variable {env : Envelope p B} {ν : ProbabilityMeasure ℝ} {S : ℝ} {x₀ : Rows n p}

open HD44.Six.Osc
variable {X τ : ℝ}

/-- Inputs at a single sample size and level. The two runs use the same
derivative sheets. Every probability comparison in Run and Observed
is on an individual intersection or a boundary exception. -/
structure LocalData (P : RowLaw p) (n : ℕ) [NeZero n] (F : Mat p)
    (q η a M κ K T C B H A Z S X δ : ℝ)
    (ap : 2 ≤ A) (upper : ∑ j, expenses F q A j ≤ incidencePrice A K T) where
  extra : Weights p C
  env : Envelope p B
  kernel : Kernel env n
  val : ∀ x, good P M Z δ (env.weights (augment extra ap upper)) x →
    ∀ i, |collect n (kernel x a i)| ≤ env.coef i
  slope : ∀ x, good P M Z δ (env.weights (augment extra ap upper)) x →
    ∀ i t, |t-a| ≤ η/2 → ∃ d : ℝ, HasDerivAt (fun u => collect n (kernel x u i)) d t ∧ |d| ≤ env.coef i
  run : ∀ x, good P M Z δ (env.weights (augment extra ap upper)) x →
    ∀ ν, ν = Wild45.W₁ ∨ ν = Wild45.W₂ → ∀ t, |t-a| ≤ η/2 →
      Nonempty (Run ν kernel F x q A T κ t (budget n 0 (env.weights (augment extra ap upper)) x) S)
  poly : Faces n p
  U : ∀ j, Majorant (augment extra ap upper) j H
  paths : ∀ x, good P M Z δ (env.weights (augment extra ap upper)) x → ∀ j,
    Nonempty (PathData P x q (a-h env (assemble kernel) x a) (poly j x) (U j))
  pop : Observed P poly F q A T κ a
  form : Cubic.Empirical P X poly

theorem local_to_empirical (kp : 0 < κ) (kp' : 0 < K) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (ap : 2 ≤ A) (sn : 0 ≤ S) (ep : 0 < η)
    (upper : ∑ j, expenses F q A j ≤ incidencePrice A K T)
    (room : combined A K T + 3*S ≤ HD44.Six.scale J Z)
    (room' : combined A K T ≤ L)
    {δ' : ℝ} (le : δ' ≤ δ)
    (w : LocalData P n F q η a M κ K T C B H A Z S X δ ap upper) :
    Nonempty (EmpiricalData P n q η a M (allocateCost C A K T) B J Z L δ' H X) := by
  obtain ⟨dom,res,add⟩ := reserve w.extra ap upper
  have extend (x : Rows n p) (g : good P M Z δ' (w.env.weights (augment w.extra ap upper)) x) :
      good P M Z δ (w.env.weights (augment w.extra ap upper)) x :=
    ⟨g.1,g.2.1,g.2.2.trans_le le⟩
  exact ⟨⟨w.env,assemble w.kernel,augment w.extra ap upper,dom,res,
    fun x hx => controlled_assemble ep w.kernel x (w.val x (extend x hx)) (w.slope x (extend x hx)),
    fun x hx ν hv => fitted_law kp kp' law fac loc ap sn _ w.kernel dom add room
      (w.run x (extend x hx) ν hv),
    w.poly,w.U,fun x hx => w.paths x (extend x hx),observed_law kp kp' law fac loc ap room' w.pop,
    w.form⟩⟩

def IntersectionCore (η M κ K b ρ : ℝ) : Prop :=
  ∃ C B H A Z S X δ τ : ℝ,
    0 ≤ C ∧ 0 ≤ B ∧ 0 < H ∧ 2 ≤ A ∧ 1 ≤ Z ∧ 0 ≤ S ∧ 1+4*M ≤ X ∧ 0 < δ ∧ 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q (locationCost η K) →
        lowerChart P n M 4 q η →
          ∀ F : Mat p, Factor P F → ∀ ap : 2 ≤ A,
            ∀ upper : ∑ j, expenses F q A j ≤ incidencePrice A K (locationCost η K),
              Nonempty (LocalData P n F q η a M κ K (locationCost η K) C B H A Z S X δ ap upper)

theorem empirical_of_intersections (kp : 0 < κ) (kp' : 0 < K) (ep : 0 < η)
    (core : IntersectionCore η M κ K b ρ) : EmpiricalCore η M κ K b ρ := by
  obtain ⟨C,B,H,A,Z,S,X,δ,τ,cn,bn,hp,ap,zp,sn,xp,dp,tp,data⟩ := core
  let T := locationCost η K
  have cp : 0 ≤ allocateCost C A K T := by
    have : 0 ≤ A := by linarith
    unfold allocateCost incidencePrice price;positivity
  refine ⟨allocateCost C A K T,B,H,Z,X,cp,bn,hp,zp,xp,?_⟩
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop (combined A K T + 3*S),eventually_ge_atTop (0:ℝ)] with J hj jn
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop (combined A K T)] with L hl
  apply Eventually.frequently
  filter_upwards [Ioc_mem_nhdsGT dp] with δ' hd
  refine ⟨τ,tp,?_⟩
  intro n p nn pp rs P law a ha q loc low
  obtain ⟨F,fac⟩ := factor_exists kp.le law.spec
  have u := total_expenses kp' law fac loc (by linarith : 1 ≤ A)
  obtain ⟨w⟩ := data n p rs P law a ha q loc low F fac ap u
  have room : combined A K T + 3*S ≤ HD44.Six.scale J Z := by
    unfold HD44.Six.scale;nlinarith [mul_nonneg jn (exp_pos Z).le]
  exact local_to_empirical kp kp' law fac loc ap sn ep u room hl hd.2 w

/-- Conditional reduction. This result does not assert IntersectionCore. -/
theorem coverage_from_intersections (en : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kn : 0 < κ) (kp : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (core : IntersectionCore η M κ K b ρ) : HD44.Target η M κ K b ρ :=
  coverage_from_empirical_jets en eu mn kn.le kp bp ru
    (empirical_of_intersections kn kp en core)

end Counts
end HD44.Six
