import HD44.GJetGraph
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
structure Frame (ι E : Type) where
  axis : ι → E
  mark : ι → ℝ
  nn : ∀ i,0 ≤ mark i
namespace Frame
variable (d : Frame ι E) (z : E) {f g : E → ℝ}

def fee (b : Bool) (i : ι) := if b then d.mark i else 0
theorem fee_nn (b : Bool) (i : ι) : 0 ≤ d.fee b i := by
  unfold fee;split;exact d.nn i;exact le_rfl

/-- Cumulative absolute derivatives. The marked mode charges each occurrence
of a distinguished label, without exponentiating the charge for repeats. -/
def cost : ℕ → Bool → (E → ℝ) → ℝ
  | 0, _, f => |f z|
  | k+1, b, f => |f z| + ∑ i,
      (cost k b (along (d.axis i) f) + d.fee b i * cost k false (along (d.axis i) f))

theorem pos (k : ℕ) (b : Bool) (f : E → ℝ) : 0 ≤ d.cost z k b f := by
  induction k generalizing f b with
  | zero => exact abs_nonneg _
  | succ k ih =>
    rw [cost]
    exact add_nonneg (abs_nonneg _) (sum_nonneg fun i _ =>
      add_nonneg (ih _ _) (mul_nonneg (d.fee_nn b i) (ih _ _)))

theorem floor (k : ℕ) (b : Bool) (f : E → ℝ) : |f z| ≤ d.cost z k b f := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    rw [cost]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ =>
      add_nonneg (d.pos z k _ _) (mul_nonneg (d.fee_nn b i) (d.pos z k _ _)))

theorem layer (k : ℕ) (b : Bool) (f : E → ℝ) :
    (∑ i,(d.cost z k b (along (d.axis i) f) +
      d.fee b i * d.cost z k false (along (d.axis i) f))) ≤ d.cost z (k+1) b f := by
  rw [cost];exact le_add_of_nonneg_left (abs_nonneg _)

theorem component (k : ℕ) (b : Bool) (f : E → ℝ) (i : ι) :
    d.cost z k b (along (d.axis i) f) ≤ d.cost z (k+1) b f := by
  refine le_trans ?_ (d.layer z k b f)
  refine le_trans ?_ (single_le_sum ?_ (mem_univ i))
  · exact le_add_of_nonneg_right (mul_nonneg (d.fee_nn b i) (d.pos z k _ _))
  · exact fun j _ => add_nonneg (d.pos z k _ _) (mul_nonneg (d.fee_nn b j) (d.pos z k _ _))

theorem mono (k : ℕ) (b : Bool) (f : E → ℝ) : d.cost z k b f ≤ d.cost z (k+1) b f := by
  induction k generalizing b f with
  | zero => exact d.floor z 1 b f
  | succ k ih =>
    rw [cost,cost]
    exact add_le_add le_rfl (sum_le_sum fun i _ =>
      add_le_add (ih _ _) (mul_le_mul_of_nonneg_left (ih _ _) (d.fee_nn b i)))

theorem off (k : ℕ) (b : Bool) (f : E → ℝ) : d.cost z k false f ≤ d.cost z k b f := by
  induction k generalizing b f with
  | zero => exact le_rfl
  | succ k ih =>
    rw [cost,cost]
    exact add_le_add le_rfl (sum_le_sum fun i _ =>
      add_le_add (ih _ _) (mul_le_mul_of_nonneg_right (show d.fee false i ≤ d.fee b i
        from d.fee_nn b i) (d.pos z k _ _)))

theorem congr (k : ℕ) (b : Bool) (eq : f =ᶠ[𝓝 z] g) :
    d.cost z k b f = d.cost z k b g := by
  induction k generalizing b f g with
  | zero => rw [cost,cost,eq.self_of_nhds]
  | succ k ih =>
    rw [cost,cost,eq.self_of_nhds]
    congr 1
    apply sum_congr rfl
    intro i _
    have a : along (d.axis i) f =ᶠ[𝓝 z] along (d.axis i) g :=
      (eq.fderiv (𝕜:=ℝ)).mono fun _ h => DFunLike.congr_fun h _
    rw [ih _ a,ih _ a]

end Frame

end HD44.Six.Counts.SparseRank.Tilt.Jet
