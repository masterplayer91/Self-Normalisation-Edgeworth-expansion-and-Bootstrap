import HD44.ActiveBlocks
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

def active (n p : ℕ) : Finset (Finset (Fin p)) :=
  univ.filter fun I => I.Nonempty ∧ I.card ≤ order n p

omit [NeZero p] [NeZero n] in
theorem active_info (I : ↥(active n p)) : I.val.Nonempty ∧ I.val.card ≤ order n p :=
  (mem_filter.mp I.property).2

/-- All positive orders use the same family of block factors. Existence,
the sum over ordered partials, and the location at the fitted root hold
without requiring ellipticity of the full fitted matrix. -/
theorem fitted_derivatives (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (rs : goalRate n p < window η M K T κ) (cl : closeGram P M 4 Y) :
    ∃ G : ↥(active n p) → Mat p,
      (∀ I : ↥(active n p), ∀ i ∈ I.val, ∀ j ∈ I.val,
        (G I * (G I).transpose) i j = gram Y i j / n) ∧
      (∀ I : ↥(active n p), ∀ (σ : I.val → Bool) (t : Vec p) (j : Fin p) (js : List (Fin p)),
        HasDerivAt (fun u : ℝ => mixed (normalMass (G I) I.val σ t) (js.map basis) (u • basis j))
          (mixed (normalMass (G I) I.val σ t) ((j::js).map basis) 0) 0) ∧
      ∀ (a : ℝ), padded η a → ∀ (m : ℕ) (Z : ℝ), 0 ≤ Z →
       (∑ I : ↥(active n p), ∑ σ : I.val → Bool, ∑ js : Fin m → I.val,
          Z^I.val.card * |mixed (normalMass (G I) I.val σ (marginAt Y (root Y q a)))
           ((labelsOf I.val js).map basis) 0|) ≤
       blockPrice m T κ * price K T (expBase T κ (radius M) (√T) Z) * √(Dsize n p)^m := by
  obtain ⟨F,fac⟩ := factor_exists kp.le law.spec
  have r := regime mn kp (lt_min_iff.mp rs).1
  have ctrl := uniform_control mn ep kp ku law loc lo rs cl
  let sys := fun I : ↥(active n p) => Classical.choice (system_exists kp law fac
    (active_info I).1 (scatter_chart mn r cl (active_info I).2) r.patchable)
  refine ⟨fun I => (sys I).G,?_,fun I => normal_derivative (sys I),?_⟩
  · intro I i hi j hj
    rw [(sys I).cov]; exact if_pos ⟨hi,hj⟩
  · intro a pa m Z zn
    exact full_price kp ku law fac loc zn _ (fun I => (active_info I).1) _ sys
      (fun _ _ => marginAt Y (root Y q a))
      (fun _ _ j _ => margin_lower law.std cl r loc (ctrl.root_spec pa).1 j) m

def fittedBase (M T κ : ℝ) := (1+blockPrice 0 T κ)*base M T κ

theorem fitted_diagonal (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (cl : closeGram P M 4 Y) (pa : padded η a) :
    let f := hits Y (root Y q a)
    f ∅ = 1 ∧ partialSum f univ (order n p) = a ∧
    ∀ I, I.card ≤ order n p → |f I| ≤ cover (table F q) (fittedBase M T κ) I := by
  have r := regime mn kp (lt_min_iff.mp rs).1
  have g := (uniform_control mn ep kp ku law loc lo rs cl).root_spec pa
  have eq : hits Y (root Y q a) ∅ = 1 := by simp [hits]
  refine ⟨eq,g.2,?_⟩
  intro I size
  rcases eq_empty_or_nonempty I with rfl|ne
  · rw [eq,abs_one,cover,joint_eq]
    letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
    simp
  have h := hit_cost mn kp law fac loc cl r g.1 ne size
  have hn : 0 ≤ hits Y (root Y q a) I := measureReal_nonneg
  rw [abs_of_nonneg hn]
  refine (le_mul_of_one_le_left hn (one_le_pow₀ (Real.one_le_exp (by norm_num)))).trans (h.trans ?_)
  rw [cover,cover,fittedBase,mul_pow,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (joint_nn (table_nn _ _) _)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg base_nn _)
  have bp := block_price_nn (m:=0) (T:=T) kp
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (by linarith : 1 ≤ 1+blockPrice 0 T κ) ne.card_pos.ne')

end SparseRank
end Counts
end HD44.Six
