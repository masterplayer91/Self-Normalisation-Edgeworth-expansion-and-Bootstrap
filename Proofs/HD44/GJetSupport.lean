import HD44.GJetInvoice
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

def Local (d : Frame ι E) (a : ℝ) (f : E → ℝ) :=
  ∀ i, d.mark i ≤ a ∨ ∀ (x : E) (t : ℝ), f (x + t • d.axis i) = f x

theorem local_along (h : d.Local A f) (v : E) : d.Local A (along v f) := by
  intro i
  rcases h i with a|a
  · exact .inl a
  right
  intro x t
  have e : (fun y => f (y + t • d.axis i)) = f := funext (fun y => a y t)
  rw [along,←fderiv_comp_add_right,e]
  rfl

theorem vanish {v : E} (h : ∀ (x : E) (t : ℝ), f (x + t • v) = f x) :
    along v f = fun _ => 0 := by
  funext x
  by_cases hx : DifferentiableAt ℝ f x
  · have hd : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
    have hf : DifferentiableAt ℝ f (x + (0:ℝ) • v) := by simpa using hx
    have d' := hf.hasFDerivAt.comp_hasDerivAt 0 hd
    change HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f (x + (0:ℝ) • v) v) 0 at d'
    simp only [h,zero_smul,add_zero] at d'
    exact d'.unique (hasDerivAt_const 0 (f x))
  · simp [along,fderiv_zero_of_not_differentiableAt hx]

theorem mark_bound (a : 0 ≤ A) (h : d.Local A f) (k : ℕ) :
    d.cost z k true f ≤ (1 + k*A) * d.cost z k false f := by
  induction k generalizing f with
  | zero => simp [cost]
  | succ k ih =>
    rw [cost,cost,mul_add,mul_sum]
    have a1 : 1 ≤ 1 + ((k+1:ℕ):ℝ)*A := le_add_of_nonneg_right (by positivity)
    refine add_le_add (le_mul_of_one_le_left (abs_nonneg _) a1) ?_
    apply sum_le_sum
    intro i _
    rcases h i with e|e
    · have ii := ih (d.local_along h (d.axis i))
      have u := mul_le_mul_of_nonneg_right e (d.pos z k false (along (d.axis i) f))
      refine (add_le_add ii u).trans_eq ?_
      simp [fee]
      ring
    · simp [vanish e,d.zero_cost]

theorem same_cost (e : Frame ι E) (eq : d.axis = e.axis) (k : ℕ) (f : E → ℝ) :
    d.cost z k false f = e.cost z k false f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp [cost,fee,eq,ih]

end Frame

end HD44.Six.Counts.SparseRank.Tilt.Jet
