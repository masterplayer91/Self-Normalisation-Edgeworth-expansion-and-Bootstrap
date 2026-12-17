import HD44.PopRetProjection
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


/-- Existing outside-block term, the deterministic centering shift, and
the values from the failed preliminary rows. -/
def frozenBase (n : ℕ) (F : Fin p → Cubic p) (U : ∀ j, Fin (F j).count → ℝ)
    (E : Set (Vec p)) (X : Rows m p) :=
  fun j r => U j r + ∑ i ∈ (kept E X)ᶜ,(F j).row n r (X i)

theorem refill_base (n : ℕ) (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ)
    (E : Set (Vec p)) (X Y : Rows m p) :
    after n F V (refill E X Y) =
      after n F (frozenBase n F V E X) (project (kept E X) Y) := by
  funext j r
  simp only [after,frozenBase,changeBy,refill_sum E ((F j).row n r),add_assoc]

theorem block_meas (n : ℕ) [NeZero n] (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ)
    (s d z : Vec p) (t : ℝ) (m : ℕ) :
    Measurable (fun X : Rows m p => blockWave n F V s d z t X) := by
  have nm : Measurable (fun X : Rows m p => numerator n s z X) :=
    Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ =>
      measurable_const.mul (measurable_const.mul ((measurable_pi_apply j).comp
        (clip_meas.comp (measurable_pi_apply i))))))
  have cm (d : Vec p) : Measurable (fun X : Rows m p => cubicPart F (after n F V X) d) :=
    Finset.measurable_sum _ (fun j _ => measurable_const.mul
      (Finset.measurable_sum _ (fun r _ => measurable_const.mul
        ((measurable_const.add (Finset.measurable_sum _ (fun i _ =>
          ((F j).row_m n r).comp (measurable_pi_apply i)))).pow_const 3))))
  have := cm z
  have := cm d
  unfold blockWave
  fun_prop

def angle (n : ℕ) (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ)
    (E : Set (Vec p)) (s z : Vec p) (t : ℝ) (X : Rows m p) :=
  t*((∑ i ∈ (kept E X)ᶜ, ∑ j,z j*((s j/√(n:ℝ))*clip n (X i) j)) -
   (cubicPart F (frozenBase n F V E X) z - cubicPart F V z)/√(Dsize n p))

theorem refill_wave (n : ℕ) (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ)
    (E : Set (Vec p)) (s d z : Vec p) (t : ℝ) (X Y : Rows m p) :
    blockWave n F V s d z t (refill E X Y) =
    wave (angle n F V E s z t X) *
     blockWave n F (frozenBase n F V E X) s d z t (project (kept E X) Y) := by
  have e := refill_sum E (fun x => ∑ j,z j*((s j/√(n:ℝ))*clip n x j)) X Y
  unfold blockWave wave angle numerator
  rw [←Complex.exp_add,refill_base,e]
  congr 1
  push_cast
  ring

theorem refill_norm (n : ℕ) [NeZero n] (F : Fin p → Cubic p) (V : ∀ j, Fin (F j).count → ℝ)
    (E : Set (Vec p)) (s d z : Vec p) (t : ℝ) (X : Rows m p) (W : RowLaw p) :
    ‖∫ Y,blockWave n F V s d z t (refill E X Y) ∂sample W m‖ =
    ‖∫ Y,blockWave n F (frozenBase n F V E X) s d z t Y ∂sample W (kept E X).card‖ := by
  have mp := project_mp (kept E X) W
  have u := integral_map (μ:=sample W m) mp.measurable.aemeasurable
    ((block_meas n F (frozenBase n F V E X) s d z t (kept E X).card).aestronglyMeasurable)
  rw [mp.map_eq] at u
  simp_rw [refill_wave]
  rw [integral_const_mul,norm_mul,wave_norm,one_mul,←u]

end Osc.Retain
end HD44.Six
