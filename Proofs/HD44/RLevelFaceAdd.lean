import HD44.RLevelFaceCharge
import HD44.GJetAdditive
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (faceWave On signDir contract faceScore)
open Wild45 (W₁ W₂)
open Tilt.Jet (influence)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ y : ℝ} {q t : ℝ} {f : Score p} {j : Fin p}
variable {ω : Weights p C} {I : Finset (Fin p)} {s θ d : Vec p}

open scoped ContDiff
open Steps Tilt.Jet
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R g : E × ℝ → ℝ} {z : E × ℝ}
variable {η T : ℝ} {x₀ : Arr p} {D : Rows n p}

variable {wt : Weights p A} {a u : ℝ} {r : Fin p}

theorem along_translate (f : E → ℝ) (w v : E) :
    along v (fun y => f (w + y)) = fun y => along v f (w + y) := by
  funext y
  rw [along,fderiv_comp_add_left,along]

theorem translate_cost (d : Frame ι E) (z w : E) (k : ℕ) (b : Bool) (f : E → ℝ) :
    d.cost z k b (fun y => f (w + y)) = d.cost (w+z) k b f := by
  induction k generalizing f b with
  | zero => rfl
  | succ k ih =>
    rw [Frame.cost,Frame.cost]
    simp only [along_translate,ih]

theorem center_cost (Y : Rows n p) (x₀ : Arr p) (u : ℝ)
    (d : Frame ι (Spec p)) (k : ℕ) (b : Bool) :
    d.cost (0,u) k b (centeredRank Y x₀) = d.cost (x₀,u) k b (rawRank Y) := by
  simpa [centeredRank,rawRank] using
    translate_cost d (0,u) (x₀,0) k b (rawRank Y)

theorem horizontal_mono (d : Frame (Option ι) (E × ℝ)) (z : E × ℝ)
    {k l : ℕ} (h : k ≤ l) (g : E × ℝ → ℝ) :
    markedHorizontal d z k g ≤ markedHorizontal d z l g := by
  apply sum_le_sum
  intro i _
  exact add_le_add (d.increase z h _ _) (mul_le_mul_of_nonneg_left
    (d.increase z h _ _) (d.fee_nn _ _))

theorem horizontal_sign (d : Frame (Option ι) (E × ℝ)) (z : E × ℝ)
    (hg : ContDiffAt ℝ ∞ g z) (l k : ℕ) :
    markedHorizontal d z k (fun x => (-1:ℝ)^l * g x) = markedHorizontal d z k g := by
  apply sum_congr rfl
  intro i _
  let v := d.axis (some i)
  have a : along v (fun x => (-1:ℝ)^l * g x) =ᶠ[𝓝 z] fun x => (-1:ℝ)^l * along v g x := by
    filter_upwards [diff_near hg] with x h
    rw [along,(h.hasFDerivAt.const_mul _).fderiv]
    rfl
  rw [d.congr z _ _ a,d.congr z _ _ a,d.cost_sign z (smooth_along hg v),
    d.cost_sign z (smooth_along hg v)]

theorem horizontal_sum (d : Frame (Option ι) (E × ℝ)) (z : E × ℝ)
    {ξ : Type} (S : Finset ξ) (F : ξ → E × ℝ → ℝ)
    (h : ∀ a ∈ S, ContDiffAt ℝ ∞ (F a) z) (k : ℕ) :
    markedHorizontal d z k (fun x => ∑ a ∈ S,F a x) ≤ ∑ a ∈ S,markedHorizontal d z k (F a) := by
  unfold markedHorizontal
  rw [sum_comm (s:=S)]
  apply sum_le_sum
  intro i _
  let v := d.axis (some i)
  have hb (b) : d.cost z k b (along v (fun x => ∑ a ∈ S,F a x)) ≤
      ∑ a ∈ S,d.cost z k b (along v (F a)) := by
    have e : along v (fun x => ∑ a ∈ S,F a x) =ᶠ[𝓝 z] fun x => ∑ a ∈ S,along v (F a) x := by
      have ha : ∀ᶠ x in 𝓝 z, ∀ a ∈ S,DifferentiableAt ℝ (F a) x :=
        (eventually_all_finset S).mpr (fun a ha => diff_near (h a ha))
      filter_upwards [ha] with x hx
      rw [along,(HasFDerivAt.sum (u:=S) (fun a ha => (hx a ha).hasFDerivAt)).fderiv]
      simp [along]
    rw [d.congr z k b e]
    exact d.cost_sum z S (fun a => along v (F a)) (fun a ha => smooth_along (h a ha) _) k b
  rw [sum_add_distrib,←mul_sum]
  exact add_le_add (hb true) (mul_le_mul_of_nonneg_left (hb false) (d.fee_nn _ _))

end HD44.Six.Counts.SparseRank.TrialPoly
