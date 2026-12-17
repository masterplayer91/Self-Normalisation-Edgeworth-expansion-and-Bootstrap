import HD44.WYVerified
import HD44.WYProbe
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open TrialPoly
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

variable {W : Weights p C} {b ρ δ α S σ R₀ j₀ L₀ c₀ : ℝ} {F : Mat p}
variable {ν : ProbabilityMeasure ℝ}

open Uniform.Cubic (extendI len pre_meas prefactor posWeight posWeight_meas inversion
  signedTransform signed_exchange signedLow blockTransform outside outside_meas)
variable {g : ℝ} {x : Vec p} {v : I → ℝ}


open Uniform.Cubic (lowDensity density_identity)
variable {R J U τ : ℝ}
open Uniform.Cubic (selectSigns select_abs)

open Uniform.Cubic (scaleB)
variable {V X Z sign r' : ℝ}

open GaussianPair

theorem order_dimensions (rg : Regime n p M κ) :
    order n p ≤ n ∧ (order n p : ℝ) ≤ Dsize n p := by
  have ceil : (order n p:ℝ) ≤ (⌈logInv n p⌉₊:ℝ)+1 := by exact_mod_cast (order_bounds n p).2
  have add := Nat.ceil_lt_add_one (zero_le_one.trans rg.large)
  have lim := Uniform.Cubic.log_dim_room (n:=n) (p:=p)
  have hn := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (NeZero.pos n) : (0:ℝ)<n)
  have u : (order n p : ℝ) ≤ n := by linarith only [rg.large,add,lim.1,hn,ceil]
  exact ⟨by exact_mod_cast u,by linarith only [rg.large,add,lim.2,ceil]⟩

def ProbeMass4 (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ) (i : Fin n) :=
  fullMass I (boundAt (trim Y) q t) (wave4 Y q t I κ i)

def ProbeMass33 (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ) (i j : Fin n) :=
  fullMass I (boundAt (trim Y) q t) (wave33 Y q t I κ i j)

def ProbeMass22 (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ) (i : Fin n) :=
  fullMass I (boundAt (trim Y) q t) (wave22 Y q t I κ i)

def ProbeIdentities (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ) : Prop :=
  (∀ i, ProbeMass4 Y q t I κ i = Tilt.d4 n q t (trim Y) (trim Y i) I) ∧
  (∀ i j, ProbeMass33 Y q t I κ i j = Tilt.d33 n q t (trim Y) (trim Y i) (trim Y j) I) ∧
  (∀ i, ProbeMass22 Y q t I κ i = Tilt.d22 (trim Y) q t i I)

def ProbeLimits (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ) : Prop :=
  (∀ i, Tendsto (fun k => delta4 (fun s =>
    probe n q t (trim Y) (trim Y i) 0 s 0 I) (mesh k)) atTop (𝓝 (ProbeMass4 Y q t I κ i))) ∧
  (∀ i j, Tendsto (fun k => delta33 (fun s w =>
    probe n q t (trim Y) (trim Y i) (trim Y j) s w I) (mesh k))
    atTop (𝓝 (ProbeMass33 Y q t I κ i j))) ∧
  (∀ i, Tendsto (fun k => diagDelta (trim Y) q t i k I)
    atTop (𝓝 (ProbeMass22 Y q t I κ i)))

theorem probes_iff (cen : Tilt.Central n (trim Y) q η T t) (io : I.card ≤ order n p) :
    ProbeIdentities Y q t I κ ↔ ProbeLimits Y q t I κ := by
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨fun i => by rw [a]; exact cen.fourth_tendsto _ io,
      fun i j => by rw [b]; exact cen.paired_tendsto _ _ io,
      fun i => by rw [c]; exact cen.log_tendsto i io⟩
  · rintro ⟨a,b,c⟩
    exact ⟨fun i => tendsto_nhds_unique (a i) (cen.fourth_tendsto _ io),
      fun i j => tendsto_nhds_unique (b i j) (cen.paired_tendsto _ _ io),
      fun i => tendsto_nhds_unique (c i) (cen.log_tendsto i io)⟩

def GaussianProbes (η M κ K b ρ : ℝ) : Prop :=
  let T := locationCost η K
  ∀ (n p : ℕ) [NeZero n] [NeZero p],
  ∀ P : RowLaw p, Laws P M κ K b ρ →
  ∀ Y : Rows n p, Regime n p M κ → Mill.design P M Y →
  ∀ q t, Tilt.Central n (trim Y) q η T t →
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ProbeIdentities Y q t I κ

end HD44.Six.Counts.SparseRank.Tiles
