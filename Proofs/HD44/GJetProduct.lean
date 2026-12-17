import HD44.GJetAdd
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]
namespace Frame
variable (d : Frame ι E) (z : E) {f g : E → ℝ}

theorem smaller {b e : Bool} (he : e = b ∨ e = false) (k : ℕ) (f : E → ℝ) :
    d.cost z k e f ≤ d.cost z k b f := by
  rcases he with rfl|rfl
  · exact le_rfl
  · exact d.off z k b f

theorem collect (b : Bool) (X : ι → Bool → ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ i e, e = b ∨ e = false → X i e ≤
      A * d.cost z k e (along (d.axis i) f) + B * d.cost z k e (along (d.axis i) g)) :
    (∑ i,(X i b + d.fee b i * X i false)) ≤
      A * d.cost z (k+1) b f + B * d.cost z (k+1) b g := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (d.layer z k b f) ha)
    (mul_le_mul_of_nonneg_left (d.layer z k b g) hb))
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  exact (add_le_add (h i b (.inl rfl)) (mul_le_mul_of_nonneg_left
    (h i false (.inr rfl)) (d.fee_nn b i))).trans_eq (by ring)

theorem cost_prod (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (k : ℕ) (b : Bool) :
    d.cost z k b (f * g) ≤ (3:ℝ)^k * d.cost z k b f * d.cost z k b g := by
  induction k generalizing f g b with
  | zero => simp [cost,abs_mul]
  | succ k ih =>
    have fp := d.pos z (k+1) b f
    have gp := d.pos z (k+1) b g
    have hp : 0 ≤ (3:ℝ)^k := by positivity
    have h0 : |(f*g) z| ≤ (3:ℝ)^k * d.cost z (k+1) b f * d.cost z (k+1) b g := by
      rw [Pi.mul_apply,abs_mul]
      apply mul_le_mul _ (d.floor z _ _ _) (abs_nonneg _) (mul_nonneg hp fp)
      exact (d.floor z _ _ _).trans (le_mul_of_one_le_left fp (one_le_pow₀ (by norm_num)))
    rw [cost]
    have h := d.collect (f:=f) (g:=g) (k:=k) z b
      (fun i e => d.cost z k e (along (d.axis i) (f*g))) (mul_nonneg hp gp)
      (mul_nonneg hp fp) (by
        intro i e he
        have af := smooth_along hf (d.axis i)
        have ag := smooth_along hg (d.axis i)
        dsimp only
        rw [d.congr z _ _ (along_prod z hf hg _)]
        refine le_trans (d.cost_add z (af.mul hg) (hf.mul ag) k e) (add_le_add ?_ ?_)
        · refine (ih af hg e).trans ?_
          exact (mul_le_mul_of_nonneg_left
            ((d.smaller z he k g).trans (d.mono z k b g)) (mul_nonneg hp (d.pos z k e _))).trans_eq
              (by ring)
        · refine (ih hf ag e).trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((d.smaller z he k f).trans (d.mono z k b f)) hp) (d.pos z k e _))
    exact (add_le_add h0 h).trans_eq (by ring)

end Frame

end HD44.Six.Counts.SparseRank.Tilt.Jet
