import HD44.LocalExpansion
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

abbrev Sheet (p : ℕ) := Finset (Fin p) → ℝ

def collect (n : ℕ) (f : Sheet p) := partialSum f univ (depth n)

theorem collect_add (f g : Sheet p) :
    collect n (fun I => f I+g I) = collect n f + collect n g := by
  simp only [collect,partialSum,layer,sum_add_distrib,mul_add]

theorem collect_mul (c : ℝ) (f : Sheet p) :
    collect n (fun I => c*f I) = c * collect n f := by
  unfold collect partialSum layer
  rw [mul_sum]
  apply sum_congr rfl;intro i _
  rw [←mul_sum,mul_left_comm]

theorem collect_sum {ι : Type*} [Fintype ι] (f : ι → Sheet p) :
    collect n (fun I => ∑ i,f i I) = ∑ i,collect n (f i) := by
  unfold collect partialSum layer
  rw [sum_comm (s:=(univ:Finset ι))]
  apply sum_congr rfl;intro i _
  rw [←mul_sum,sum_comm]

/-- Finite signed intersection contributions, before weighting with the
empirical fourth-moment and paired third-moment products. -/
abbrev Kernel (env : Envelope p B) (n : ℕ) :=
  Rows n p → ℝ → Fin env.count → Sheet p

variable {env : Envelope p B}

def assemble (G : Kernel env n) : Table env n := fun x t i => collect n (G x t i)

def fittedSheet (G : Kernel env n) (base : Sheet p) (x : Rows n p) (r t : ℝ) : Sheet p :=
  fun I => base I + ∑ i, ((if isSingle (env.term i) then r else 1)*value x (env.term i))*G x t i I

theorem fitted_identity (G : Kernel env n) (base : Sheet p) (x : Rows n p) (r t : ℝ)
    (diag : collect n base = t) :
    collect n (fittedSheet G base x r t) = t + contraction env (assemble G) r x t := by
  unfold fittedSheet
  rw [collect_add,diag,collect_sum]
  apply congrArg (fun a => t+a)
  apply sum_congr rfl
  intro i _
  rw [collect_mul];unfold assemble;ring

theorem population_identity (base : Sheet p) {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (G : ι → Sheet p)
    (diag : collect n base = a - ∑ i,w i*collect n (G i)) :
    collect n (fun I => base I + ∑ i, w i*G i I) = a := by
  rw [collect_add,collect_sum,diag];simp only [collect_mul,sub_add_cancel]

def interval (a η : ℝ) := Set.Icc (a-η/2) (a+η/2)

theorem controlled_assemble (ep : 0 < η) (G : Kernel env n) (x : Rows n p)
    (val : ∀ i, |collect n (G x a i)| ≤ env.coef i)
    (reg : ∀ i t, |t-a| ≤ η/2 →
      ∃ d : ℝ, HasDerivAt (fun u => collect n (G x u i)) d t ∧ |d| ≤ env.coef i) :
    Controlled env (assemble G) x η a := by
  refine ⟨val,?_⟩
  intro t ht i
  let f := fun u => collect n (G x u i)
  have v : ∀ u ∈ interval a η, HasDerivWithinAt f (deriv f u) (interval a η) u ∧
      ‖deriv f u‖ ≤ env.coef i := by
    intro u hu
    obtain ⟨d,g,h⟩ := reg i u (abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩)
    change HasDerivAt f d u at g
    rw [g.deriv,Real.norm_eq_abs]
    exact ⟨g.hasDerivWithinAt,h⟩
  have ta : t ∈ interval a η := ⟨by linarith [(abs_le.mp ht).1],by linarith [(abs_le.mp ht).2]⟩
  have aa : a ∈ interval a η := ⟨by linarith,by linarith⟩
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (v u hu).1) (fun u hu => (v u hu).2) (convex_Icc _ _) aa ta

end Counts
end HD44.Six
