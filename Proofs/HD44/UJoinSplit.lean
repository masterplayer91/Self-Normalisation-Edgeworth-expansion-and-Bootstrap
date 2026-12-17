import HD44.PopRetPopulation
import HD44.PopRetFrozenTail
import HD44.PopRetExceptions
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Uniform.Cubic (On dir_l1_general)
open Counts.SparseRank (order)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m h : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {G L A B B₀ J R S M t u : ℝ} {E : Set (Vec p)} {I : Finset (Fin p)}
variable {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}
variable {s r₀ z θ : Vec p}

namespace Join

lemma append_mp (Q : RowLaw p) (m h : ℕ) :
    MeasurePreserving (fun a : Rows m p × Rows h p => Fin.append a.2 a.1)
      ((sample Q m).prod (sample Q h)) (sample Q (h+m)) := by
  have ma : Measurable (fun a : Rows m p × Rows h p => Fin.append a.2 a.1) := by
    apply measurable_pi_lambda
    intro i
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact (measurable_pi_apply i).comp measurable_snd
    | right i =>
      simp only [Fin.append_right]
      exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨ma, Eq.symm (Measure.pi_eq ?_)⟩
  intro f hf
  let l := fun i : Fin h => f (Fin.castAdd m i)
  let r := fun i : Fin m => f (Fin.natAdd h i)
  have e : (fun a : Rows m p × Rows h p => Fin.append a.2 a.1) ⁻¹' Set.univ.pi f =
      Set.univ.pi r ×ˢ Set.univ.pi l := by
    ext a
    simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod]
    constructor
    · intro u
      exact ⟨fun i => by simpa [r] using u (Fin.natAdd h i),
        fun i => by simpa [l] using u (Fin.castAdd m i)⟩
    · rintro ⟨ur,ul⟩ i
      induction i using Fin.addCases with
      | left i => simpa [l] using ul i
      | right i => simpa [r] using ur i
  rw [Measure.map_apply ma (MeasurableSet.univ_pi hf),e,Measure.prod_prod,sample,sample,
    Measure.pi_pi,Measure.pi_pi,Fin.prod_univ_add,mul_comm]

lemma append_after (n : ℕ) (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ)
    (X : Rows h p) (Y : Rows m p) :
    after n F V (Fin.append X Y) = after n F (after n F V Y) X := by
  funext j i
  simp only [after,changeBy,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
  ring

def angle (n : ℕ) (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ)
    (s z : Vec p) (t : ℝ) (Y : Rows m p) :=
  t*(numerator n s z Y - (cubicPart F (after n F V Y) z - cubicPart F V z)/√(Dsize n p))

lemma append_wave (n : ℕ) (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ)
    (s r₀ z : Vec p) (t : ℝ) (X : Rows h p) (Y : Rows m p) :
    blockWave n F V s r₀ z t (Fin.append X Y) =
      wave (angle n F V s z t Y) * blockWave n F (after n F V Y) s r₀ z t X := by
  have e : numerator n s z (Fin.append X Y) = numerator n s z X + numerator n s z Y := by
    simp only [numerator,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
  unfold blockWave wave angle
  rw [←Complex.exp_add, append_after, e]
  congr 1
  push_cast
  ring

end Join

end HD44.Six.Osc.Retain
