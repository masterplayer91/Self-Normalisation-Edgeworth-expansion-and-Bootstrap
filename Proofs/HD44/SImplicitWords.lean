import HD44.SImplicitMixed
import HD44.SCommon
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


variable [NeZero n] [NeZero p]
open Canon
open TrialPoly (basisVec pulse)
variable {D : Rows m p} {P : RowLaw p} {I : Finset (Fin p)} {x₀ : Slot p → ℝ}
  {L : Fin d → Fin p → Params p} {j : Fin p} {sn : 0 ≤ s}

def encode (tw : Jet.Tuple p d × (Fin l → Slot p)) : Fin (d+l) → Canon.Axis p d :=
  Fin.append (fun i => some (.inr (i,tw.1 i))) (fun j => some (.inl (tw.2 j)))

theorem encode_inj : Function.Injective (encode (p:=p) (d:=d) (l:=l)) := by
  intro a b h
  apply Prod.ext
  · funext i
    simpa [encode] using congrFun h (Fin.castAdd l i)
  · funext i
    simpa [encode] using congrFun h (Fin.natAdd d i)

theorem word_fee (t : Jet.Tuple p d) (w : Fin l → Slot p) :
    (∑ i,(Canon.axes n q L j s sn).fee true (encode (t,w) i)) =
      (∑ i,pulse j s (t i)) + (∑ i,mark j s (w i)) := by
  rw [Fin.sum_univ_add]
  simp [Jet.Frame.fee,encode,Canon.axes]

theorem word_axes (t : Jet.Tuple p d) (w : Fin l → Slot p) :
    List.ofFn (fun i => ((Canon.axes n q L j s sn).axis (encode (t,w) i)).1) =
      List.ofFn (fun i => ((0 : Slot p → ℝ), (√(n:ℝ) / q) • L i (t i))) ++
      List.ofFn (fun i => (basisVec (w i),(0:Params p))) := by
  rw [List.ofFn_add]
  simp [encode,Canon.axes,Canon.vector]

variable {R g : Full p → ℝ} {u : Canon.Input p → ℝ} {z : Canon.Input p}

/-- Ordered words with all lane axes before the slot axes form a subset of
the full tree. Keeping the position index makes the injection exact even
when the same lane direction occurs several times. -/
theorem word_bound (hr : ContDiffAt ℝ ∞ R (z,u z)) (hg : ContDiffAt ℝ ∞ g (z,u z))
    (hu : ContDiffAt ℝ ∞ u z) (nz : vert R (z,u z) ≠ 0)
    (eq : ∀ᶠ y in 𝓝 z, R (y,u y) = a) (l : ℕ) :
    (∑ t : Jet.Tuple p d,∑ w : Fin l → Slot p,
      (1 + ((∑ i,pulse j s (t i)) + ∑ i,mark j s (w i))) *
       |jet (List.ofFn (fun i => ((0 : Slot p → ℝ), (√(n:ℝ) / q) • L i (t i))) ++
        List.ofFn (fun i => (basisVec (w i),(0:Params p)))) (restrictGraph u g) z|) ≤
      (Canon.axes n q L j s sn).tree (z,u z) R (d+l) true g := by
  let e := encode (p:=p) (d:=d) (l:=l)
  let F := Canon.axes n q L j s sn
  rw [Jet.Frame.tree_eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.image e)) (fun u _ _ => mul_nonneg (add_nonneg zero_le_one
      (sum_nonneg fun i _ => F.fee_nn true (u i))) (abs_nonneg _)))
  rw [sum_image (show Function.Injective e from encode_inj).injOn,Fintype.sum_prod_type]
  apply sum_le_sum
  intro t _
  apply sum_le_sum
  intro w _
  dsimp only [e]
  rw [word_fee,word_axes,graph_jet hr hg hu nz eq]

end HD44.Six.Osc.Cubic.Observed.Implicit
