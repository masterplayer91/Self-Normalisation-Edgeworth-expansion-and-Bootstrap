import HD44.XHSFused
import HD44.XLowMarks
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {E Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace E]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℂ}
variable {A B C H R U X Y L : ℝ} {n p : ℕ}
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Osc.Cubic.Observed
variable {l N : ℕ} [NeZero p]
namespace HighSum
variable [NeZero n] {P : RowLaw p} {θ d : Vec p} {I : Finset (Fin p)}
    {M K D u : ℝ}

theorem no_pair {ι : Type} [Fintype ι] (hc : 4 ≤ Fintype.card ι) :
    (univ : Finset ι) ≠ ∅ ∧ (∀ i, univ ≠ ({i} : Finset ι)) ∧
      (∀ i j, univ ≠ ({i,j} : Finset ι)) := by
  have h : 4 ≤ (univ : Finset ι).card := by simpa
  refine ⟨fun e => ?_,fun i e => ?_,fun i j e => ?_⟩
  · simp [e] at h
  · rw [e,card_singleton] at h
    omega
  · rw [e] at h
    have q := card_insert_le i ({j} : Finset ι)
    rw [card_singleton] at q
    omega
end HighSum
open HighSum
variable {M : ℝ}

theorem sum_comparison (mn : 0 ≤ M) (lh : 3 ≤ L) (up : 3 ≤ U) (bo : 1 ≤ B) :
    ∃ G : ℝ, 0 ≤ G ∧ ∃ τ : ℝ, 0 < τ ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
      goalRate n p < τ → ∀ P : RowLaw p, standardRows P → Sixth (P:Measure (Vec p)) M →
      ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      ∀ θ d : Vec p, let α := numArg n θ d
      ∑ i, ‖α i‖ ≤ L*I.card → LowJets P n α (B*exp ((I.card:ℝ)/4)*eps n p) →
      ∀ f : Tuple p → ℂ, ∑ g, ‖f g‖ ≤ L*I.card →
      let N := MarkLF.cutoff U I n
      let c := contraction (row0 P n α) (term1 P n α) (term2 P n α)
        (fun i => f (.inl ![i])) (fun i j => f (.inr (.inl ![i,j])))
      ‖(finiteWave P n θ d f N + finiteWave P n (-θ) (-d) f N)/2 - carrierWave P n α*c‖ ≤
        ‖carrierWave P n α‖*exp (G*I.card)*goalRate n p := by
  obtain ⟨C,cn,τ,tp,t⟩ := paired_high mn lh (show 1 ≤ 3*(U+2) by linarith)
  have cg := charge_ge C B
  have gp := cn.trans cg
  have ln : 0 ≤ L := by linarith
  have bn : 0 ≤ B := zero_le_one.trans bo
  refine ⟨HighSum.charge C B+L*exp (3*C),by positivity,τ,tp,?_⟩
  intro n p _ _ rate P std mom I ne ko θ d α ha low f hf N c
  let W := carrierWave P n α
  let R := ‖W‖*exp (HighSum.charge C B*I.card)*goalRate n p
  have gn : 0 ≤ goalRate n p := by rw [←rate_eq]; positivity
  have rn : 0 ≤ R := by unfold R; positivity
  obtain ⟨nl,nu⟩ := MarkLF.cutoff_sizes (n:=n) up ne
  have kp : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have hN : 3 ≤ N := (show 3 ≤ 4 by norm_num).trans nl
  have h : OnlySmall (W * row0 P n α) (fun i => W * term1 P n α i)
      (fun i j => W * term2 P n α i j) (fused P n θ d) N R C := by
    intro ι _ hc j
    by_cases hm : Fintype.card ι ≤ 3
    · obtain ⟨e,m,q,r⟩ := low_marks low ι hm j
      have hlow := low_cost (n:=n) (p:=p) B cn kp (Nat.cast_nonneg (Fintype.card ι))
        (norm_nonneg W)
      exact ⟨fun hu => (e hu).trans hlow,fun i hu => (m i hu).trans hlow,
        fun i l hu hi => (q i l hu hi).trans hlow,fun ht => (r ht).trans hlow⟩
    · have hr : 4 ≤ Fintype.card ι := by omega
      obtain ⟨e,m,q⟩ := no_pair hr
      refine ⟨fun hu => (e hu).elim,fun i hu => (m i hu).elim,fun i l hu _ =>
        (q i l hu).elim,fun _ => ?_⟩
      have sz : (Fintype.card ι:ℝ) ≤ 3*(U+2)*(I.card * Dsize n p) :=
        le_trans (by exact_mod_cast hc) nu
      have t₁ := t n p rate P std mom I ne ko θ d ha ι hr sz j
      have t₂ := t n p rate P std mom I ne ko (-θ) (-d)
        (by rw [numArg_neg]; simpa using ha) ι hr sz j
      simp only [numArg_neg,quadSigma,Pi.neg_apply,neg_mul_neg] at t₂
      refine (fused_le t₁ t₂).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right cg (Nat.cast_nonneg _))) (norm_nonneg W)) gn)
        (exp_pos _).le
  have result := contract_sum (W * row0 P n α) (fun i => W * term1 P n α i)
    (fun i j => W * term2 P n α i j) (fused P n θ d) N f (by positivity : 0 ≤ L*I.card)
    cn rn hN hf h
  rw [fused_sum,factor_model] at result
  refine result.trans_eq ?_
  unfold R W
  rw [add_mul,exp_add]
  rw [show L * (I.card:ℝ)*exp (3*C) = L * exp (3*C) * I.card by ring]
  ring

end HD44.Six.Counts.SparseRank.Pop
