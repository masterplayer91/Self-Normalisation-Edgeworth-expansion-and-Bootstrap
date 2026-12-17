import HD44.SImplicitCost
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Implicit
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction Counts.SparseRank Counts.SparseRank.Tilt
open Steps Counts.SparseRank.Tilt.Jet
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k d m l : ℕ}
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ι ι' : Type} [Fintype ι] [Fintype ι']
variable {x : X} {v : V} {f : X × V → ℝ}
variable {B C A q s r a T η : ℝ}


theorem first_jet (hf : ContDiffAt ℝ ∞ f (x,v)) (us : List X) :
    jet us (fun y => f (y,v)) x = jet (us.map fun w => (w,(0:V))) f (x,v) := by
  induction us generalizing f with
  | nil => rfl
  | cons u us ih =>
    rw [List.map_cons,Steps.jet,Steps.jet,←ih (smooth_along hf _)]
    apply jet_congr
    have cv : ContinuousAt (fun y => (y,v)) x := continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [cv.eventually (diff_near hf)] with y hy
    have l : HasFDerivAt (fun z => (z,v)) (ContinuousLinearMap.inl ℝ X V) y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const v y)
    have d := hy.hasFDerivAt.comp y l
    unfold Steps.along
    change fderiv ℝ (f ∘ fun z => (z,v)) y u = _
    rw [d.fderiv]
    rfl

theorem append_jet (us ws : List X) (g : X → ℝ) :
    jet (us ++ ws) g = jet ws (jet us g) := by
  induction us generalizing g with
  | nil => rfl
  | cons u us ih => exact ih _

theorem mixed_jet (hf : ContDiffAt ℝ ∞ f (x,v)) (vs : List V) (us : List X) :
    jet us (fun y => jet vs (fun z => f (y,z)) v) x =
      jet (vs.map (fun w => ((0:X),w)) ++ us.map (fun w => (w,(0:V)))) f (x,v) := by
  rw [jet_near (partial_jet hf vs),append_jet,first_jet (smooth_jet hf _)]

theorem scale_prefix {g : X → ℝ} (hf : ContDiffAt ℝ ∞ g x) (r : ℝ) (L : Fin d → X)
    (ws : List X) :
    jet (List.ofFn (fun i=> r • L i) ++ ws) g x = r^d * jet (List.ofFn L ++ ws) g x := by
  induction d generalizing g with
  | zero => simp
  | succ d ih =>
    have eq := cons_sum hf (fun _ : Unit => r) (fun _ => L 0)
      (List.ofFn (fun i : Fin d => r • L i.succ) ++ ws)
    simp only [Fintype.sum_unique] at eq
    rw [List.ofFn_succ,List.cons_append,eq,List.ofFn_succ,List.cons_append,jet,jet,
      ih (smooth_along hf _) (fun i=>L i.succ)]
    ring

theorem scaled_mixed (hf : ContDiffAt ℝ ∞ f (x,v)) (hs : s ≠ 0) (b : ℝ)
    (L : Fin d → V) (w : Fin l → X) :
    jet (List.ofFn w) (fun y => jet (List.ofFn L) (fun z => f (y,z)) v / b^d) x =
      (b * s)⁻¹ ^ d * jet (List.ofFn (fun i => ((0:X),s • L i)) ++
        List.ofFn (fun j => (w j,(0:V)))) f (x,v) := by
  simp_rw [div_eq_inv_mul]
  rw [Level.times_const (smooth_partial hf _) _ _,mixed_jet hf,List.map_ofFn,List.map_ofFn]
  have hx := scale_prefix hf s (fun i => ((0:X),L i)) (List.ofFn fun j => (w j,(0:V)))
  simp only [Prod.smul_mk,smul_zero] at hx
  rw [hx,mul_inv, mul_pow,inv_pow,inv_pow]
  simp only [Function.comp_def]
  rw [mul_assoc,←mul_assoc (s ^ d)⁻¹,inv_mul_cancel₀ (pow_ne_zero _ hs),one_mul]

end HD44.Six.Osc.Cubic.Observed.Implicit
