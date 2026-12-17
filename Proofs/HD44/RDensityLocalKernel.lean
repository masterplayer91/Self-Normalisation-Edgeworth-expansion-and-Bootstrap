import HD44.RDensityLocalLow
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ T V J q c₀ d₀ τ r : ℝ}
variable {I : Finset (Fin p)} {s θ d t e : Vec p} {F : Mat p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι] {l : Labels ι p} {a : Fin p → ι → ℝ}


variable {U : Set (I → ℝ)} {f g h : (I → Bool) → (I → ℝ) → ℝ}
variable {φ : Sheet p} {z : ℝ}

/-- Uniform reduction for a single blur scale. The high-frequency
estimate is used only over the chosen central sets. -/
def SpatialReduction (M κ K C T L G c₀ d₀ J τ : ℝ) :=
  ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
  ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ K → Mill.design P M Y →
  ∀ ν, (ν = W₁ ∨ ν = W₂) → ∀ q, Location n p q T →
  ∀ (ι : Type) [Fintype ι] (l : Labels ι p) (a : Fin p → ι → ℝ),
    (∀ j, ∑ i, |a j i| ≤ C) → ∀ t : Vec p, (∀ j,d₀ ≤ t j) →
  ∀ (F : Mat p) (A V : ℝ) (e : Vec p) (φ : Sheet p),
    (SpatialLow Y l a t ν F q A T κ V e φ J L G c₀ → Spatial Y l a t ν F q A T κ V e φ J) ∧
    (Spatial Y l a t ν F q A T κ V e φ J →
      KernelEstimate (sample ν n) (fitLinear Y) (faceThreshold Y l a t) n F q A T κ V e φ)

theorem kernel_of_low (mn : 0 ≤ M) (kp : 0 < κ) (cn : 0 < C) (cp : 0 < c₀)
    (ln : 0 ≤ L) (kn : 0 ≤ K) (gn : 0 ≤ G) (tu : 1 ≤ T) (dp : 0 < d₀) :
    ∃ J : ℝ, 1 ≤ J ∧ ∃ τ : ℝ, 0 < τ ∧ SpatialReduction M κ K C T L G c₀ d₀ J τ := by
  obtain ⟨J,jp,τ,tp,red⟩ := uniform_density_reduction mn kp cn cp ln kn gn tu
  obtain ⟨δ,ds,split⟩ := uniform_sign_split C (show 0 < d₀/2 by positivity)
  obtain ⟨ε,es,sm⟩ := width_small_uniform (show 0 < d₀/4 by positivity) T
  refine ⟨J,jp,min τ (min δ ε),lt_min tp (lt_min ds es),?_⟩
  intro n p hn hp rate P Y std law des ν hv q loc ι inst l a ca t base F A V e φ
  obtain ⟨r₁,rr⟩ := lt_min_iff.mp rate
  obtain ⟨r₂,r₃⟩ := lt_min_iff.mp rr
  constructor
  · intro h I ne io
    obtain ⟨_,_,_,_,_,_,_,high⟩ := red n p r₁ P Y std law des ν hv I ne io q loc ι l
    dsimp only
    intro r hr
    obtain ⟨U,matchU⟩ := h I ne io r hr
    exact ⟨U,matchU.toMatch (fun s θ x hs ht te tx => (high s θ x hs ht te tx a ca).2)⟩
  intro h I ne io
  obtain ⟨sp,_,hp',w,tail,mc,rare,_⟩ := red n p r₁ P Y std law des ν hv I ne io q loc ι l
  refine ⟨chart Y l 51,scaleB n p I.card J q,heightB n p I.card J,mc,sp,hp',w,tail,rare,?_,?_⟩
  · have wn : 0 ≤ blurWidth n p I.card q := w ▸ (mul_pos sp hp').le
    have eq := split n p r₂ Y ι l a ca t I _ sp ν (2*blurWidth n p I.card q)
      (fun j _ => by linarith only [wn,base j,dp])
    obtain ⟨U,m⟩ := h I ne io _ (Or.inl rfl)
    rw [eq]
    have b := m.bound (fitted_integrable Y l a ν I sp _)
    exact sub_le_comm.mp ((le_abs_self _).trans ((abs_sub_comm ..).trans_le b))
  · have wn := sm n p r₃ q loc I.card io
    have eq := split n p r₂ Y ι l a ca t I _ sp ν (-(2*blurWidth n p I.card q))
      (fun j _ => by linarith only [wn,base j])
    obtain ⟨U,m⟩ := h I ne io _ (Or.inr rfl)
    rw [eq]
    exact sub_le_iff_le_add'.mp (abs_le.mp (m.bound (fitted_integrable Y l a ν I sp _))).2

end HD44.Six.Counts.SparseRank.Tiles
