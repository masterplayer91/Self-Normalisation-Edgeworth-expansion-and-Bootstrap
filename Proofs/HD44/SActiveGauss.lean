import HD44.SActiveLocal
import HD44.SCommon
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Canon
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Window Correction GaussianPair
open Counts.SparseRank Counts.SparseRank.Tilt
open Steps Tilt.Jet
open TrialPoly (pulse)
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {n p d : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {P : RowLaw p}
variable {D : Rows p p} {L : Fin d → Fin p → Params p} {diag : Bool}
variable {q η T a B s R : ℝ} {x₀ : Slot p → ℝ}

/-- Both the moving diagonal probability and the shifted numerator block
are smooth on their joint chart. Only positivity on the selected minor is used. -/
theorem gauss_smooth (eq : scatter P n x₀ = gram D) (h : Central n D q η T a)
    (hi : I.card ≤ order n p) (diag : Bool) :
    ContDiffAt ℝ ∞ (gauss P n diag I) ((x₀,0),cut n D q a) := by
  let z : Full p := ((x₀,0),cut n D q a)
  have pos := h.gate.qp.trans h.interior
  cases diag with
  | false =>
    let F := fun u : Full p => (scatter P n u.1.1,u.2,u.1.2)
    have fe : F z = (gram D,cut n D q a,0) := by simp only [F,z,eq]
    have sm : ContDiffAt ℝ ∞ F z :=
      ((smooth_scatter P n).contDiffAt.comp z contDiffAt_fst.fst).prodMk
        (contDiffAt_snd.prodMk contDiffAt_fst.snd)
    have ev : ContDiffAt ℝ ∞ (eventAt I) (F z) := by
      rw [fe]
      exact event_regular h.gate.safeX h.reg _ pos I hi
    have e : gauss P n false I = eventAt I ∘ F := by
      funext u
      simp only [gauss,moved,raw,Function.comp_apply,eventAt,F,sym_scatter,
        Bool.false_eq_true,↓reduceIte]
      rw [sym_scatter]
    rw [e]
    exact ev.comp z sm
  | true =>
    let F := fun u : Full p => ((moved P n u - gram D,(0:ℝ)),u.2)
    let G := fun w : (CovArray p × ℝ) × ℝ =>
      hits (localRows (sym (gram D+w.1.1)) I).2 w.2 I
    have e0 : append (gram D) 0 = gram D := by funext i j;simp [append]
    have fe : F z = (0,cut n D q a) := by simp [F,z,moved,raw,eq,e0]
    have sm : ContDiffAt ℝ ∞ F z :=
      ((((smooth_append P n).contDiffAt.comp z contDiffAt_fst).sub contDiffAt_const).prodMk
        contDiffAt_const).prodMk contDiffAt_snd
    have ev : ContDiffAt ℝ ∞ G (F z) := by
      rw [fe]
      exact block_regular h.gate.safeX h.reg _ pos I hi
    have e : gauss P n true I = G ∘ F := by
      funext u
      dsimp only [gauss,G,F,Function.comp_apply,↓reduceIte]
      rw [show gram D + (moved P n u - gram D) = moved P n u by abel]
      dsimp only [moved,raw]
      rw [if_pos rfl,sym_append,sym_scatter]
    rw [e]
    exact ev.comp z sm

theorem gauss_cost (hd : d ≤ 6) (sl : SingleLane L) (ne : I.Nonempty)
    (bp : 1 ≤ B)
    (words : ∀ vs : List (Axis p d), vs.length ≤ 10 →
      |jet (vs.map (vector n q L)) (gauss P n diag I) ((x₀,0),cut n D q a)| ≤
        B^I.card * |diagonal n D q a I|) (l : Fin p) (sn : 0 ≤ s) :
    (axes n q L l s sn).cost ((x₀,0),cut n D q a) 10 true (gauss P n diag I) ≤
      obsCharge n D q a (Jet.Frame.tenPrice B) (pulse l s) I := by
  have hg : Active.Predictable I (gauss P n diag I) := by
    cases diag
    · exact Active.direct P n I
    · exact Active.diagonal P n I
  let f := axes n q L l s sn
  have hs := Active.supported f hg sl (√(n:ℝ)/q) (fun _ => rfl) (fun _ _ => rfl)
  have hm := Active.marked (I:=I) f l sn rfl (fun _ => rfl) (fun _ => rfl)
  exact f.count_ten _ ne.card_pos (TrialPoly.pulse_sum_nn sn I l) bp (abs_nonneg _)
    hs (activeLetters_size hd ne) hm words

theorem gauss_cost_all (hd : d ≤ 6) (sl : SingleLane L) (bp : 1 ≤ B)
    (words : I.Nonempty → ∀ vs : List (Axis p d), vs.length ≤ 10 →
      |jet (vs.map (vector n q L)) (gauss P n diag I) ((x₀,0),cut n D q a)| ≤
        B^I.card * |diagonal n D q a I|) (l : Fin p) (sn : 0 ≤ s) :
    (axes n q L l s sn).cost ((x₀,0),cut n D q a) 10 true (gauss P n diag I) ≤
      obsCharge n D q a (Jet.Frame.tenPrice B) (pulse l s) I := by
  rcases eq_empty_or_nonempty I with e|ne
  · subst I
    have g : gauss P n diag ∅ = fun _ => 1 := by
      funext u
      cases diag <;> simp [gauss,hits,blockEvent]
    rw [g,TrialPoly.constant_cost]
    simp [obsCharge,diagonal_empty]
  exact gauss_cost hd sl ne bp (words ne) l sn

end HD44.Six.Osc.Cubic.Observed.Canon
