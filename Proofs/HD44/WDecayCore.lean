import HD44.WDecayPrice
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
open Uniform.Cubic (faceWave On signDir contract faceScore sign_norm sign_on)
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {M L K H B A κ y R W g c₀ δ : ℝ}
variable {I : Finset (Fin p)} {s θ d : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι] {q : ι → ℕ}

def AllTaylor (M κ K L : ℝ) : Prop :=
  ∀ c₀ : ℝ, ∃ W g : ℝ, 0 ≤ W ∧ 0 < g ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ K → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ θ d : Vec p, On θ I → ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) →
      On d I → ∑ j,d j^2 = 1 →
    ∀ y : ℝ, |y| ≤ c₀*√(I.card:ℝ)*(√(Dsize n p))^3 →
    ∀ (ι : Type) [Fintype ι] (q : ι → ℕ), (∀ i,q i ≤ 3) →
    ∀ (z : ι → ℂ) (j : ∀ i, Fin (q i) → Fin p × Fin p) (N : ℕ),
      3*(N:ℝ) ≤ 3*(3+2)*((I.card:ℝ)*Dsize n p) →
      ‖∫ w, MarkLF.mg Y θ d y w * MarkLF.expPartial N (MarkLF.polynomial Y z j w) ∂sample ν n‖ ≤
        exp (MarkLF.quadratic Y θ/2 - g*y^2 + MarkLF.kPrice M L*I.card + W*(∑ i, ‖z i‖))

theorem annulus_core (mn : 0 ≤ M) (kn : 0 ≤ K) (ln : 0 ≤ L) (bn : 0 ≤ B) (rn : 0 ≤ R)
    (allt : AllTaylor M κ K L) :
    ∃ H : ℝ, 1 ≤ H ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ K → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ θ d s : Vec p, On θ I → ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) →
      On d I → ∑ j,d j^2 = 1 → (∀ j, |s j| = 1) →
    ∀ y : ℝ, H*√(I.card:ℝ)*√(Dsize n p) < y → y < c₀*√(I.card:ℝ)*(√(Dsize n p))^3 →
    ∀ (ι : Type) [Fintype ι] (q : ι → ℕ), (∀ i,q i ≤ 3) →
    ∀ (a : Fin p → ι → ℝ) (j : ∀ i,Fin (q i) → Fin p × Fin p), (∀ r,∑ i,|a r i| ≤ B) →
      ‖faceWave Y (MarkLF.pad j) a s θ d y ν‖ ≤ exp (-R*((I.card:ℝ)*Dsize n p)) := by
  obtain ⟨δ,τ₁,dp,p₁,repl⟩ := MarkLF.uniform_replace mn kn ln
    (show 0 ≤ R+1 by positivity) (le_refl (3:ℝ)) κ
  obtain ⟨c₀,cp,outer,τ₂,p₂,room⟩ := decay_radius bn ln dp
  obtain ⟨W,g,wn,gp,τ₃,p₃,all⟩ := allt c₀
  obtain ⟨H,hp,bill⟩ := decay_threshold gp M K L W δ R
  let τ₄ := min (Mill.limit 1 M K) (exp (-2)^4)
  have p₄ : 0 < τ₄ := lt_min (Mill.limit_pos _ _ _ mn) (by positivity)
  refine ⟨H,hp,c₀,cp,min τ₁ (min τ₂ (min τ₃ τ₄)),lt_min p₁ (lt_min p₂ (lt_min p₃ p₄)),?_⟩
  intro n p hn hp' rate P Y std law des ν hv I ne io θ d s ht tp hd unit ss y lo hi ι i1 q qs a j ca
  simp only [τ₄,lt_min_iff] at rate
  obtain ⟨r₁,r₂,r₃,r₄,r₅⟩ := rate
  have hn' := zero_le_one.trans hp
  have yn : 0 ≤ y := le_trans (by positivity) lo.le
  have mass := decay_mass bn ln cp.le outer (room n p r₂) ht tp hd unit yn hi.le a ca
  have ht' := sign_on s ht
  have tp' : ∑ i, (signDir s θ i)^2 ≤ L*((I.card:ℝ)*Dsize n p) := by rw [sign_norm ss];exact tp
  have reg := reg_of_limit mn zero_lt_one std r₄ des
  have kd := (Uniform.Cubic.small_order (Uniform.Cubic.cutoff_log r₅).le io).2.2.1
  have quad := decay_quad reg law kn ht' tp' kd
  have e := repl n p r₁ P Y std law des ν hv I ne io (signDir s θ) (signDir s d) ht' tp'
    ι q qs (MarkLF.faceCoef n a θ d y) j y mass
  have z := all n p r₃ P Y std law des ν hv I ne io (signDir s θ) (signDir s d)
    ht' tp' (sign_on s hd) ((sign_norm ss d).trans unit) y (by rw [abs_of_nonneg yn];exact hi.le)
    ι q qs (MarkLF.faceCoef n a θ d y) j (MarkLF.cutoff 3 I n)
    (MarkLF.cutoff_sizes (le_refl (3:ℝ)) ne).2
  have il : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  rw [MarkLF.face_chart Y θ d s y ν a j qs]
  exact decay_both (one_le_mul_of_one_le_of_one_le il size_lb) e
    (z.trans (exp_le_exp.mpr (decay_exponent wn gp hp bill lo.le quad mass)))

end HD44.Six.Counts.SparseRank.TrialPoly
