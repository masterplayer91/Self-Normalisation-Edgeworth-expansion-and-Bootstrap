import HD44.XGMass
import HD44.XTailInterface
import HD44.WYTail
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {F : Mat p} {P : RowLaw p}
variable {M κ K b ρ q t h k η T : ℝ}
variable {s d θ z : Vec p} {x v : I → ℝ}
open TrialPoly (innerBall)
open Tiles (symbolMass fullMass)
variable {A H W a : ℝ}

theorem symbol_integrable {f : (I → ℝ) → (I → ℝ) → ℂ}
    (cf : Continuous (Function.uncurry f)) (z : Vec p) (n : ℕ) [NeZero n] (H W : ℝ) :
    IntegrableOn (fun x => ((∫ v in innerBall n I W, f x v)/((2*Real.pi:ℝ):ℂ)^I.card).re)
      (Uniform.Cubic.orthant I z ∩ innerBall n I H) := by
  have h : Integrable (Function.uncurry f)
      ((volume.restrict (innerBall n I H)).prod (volume.restrict (innerBall n I W))) := by
    rw [Measure.prod_restrict]
    exact cf.continuousOn.integrableOn_compact
      ((Tiles.Inner.compact_ball n I H).prod (Tiles.Inner.compact_ball n I W))
  have hi : IntegrableOn (fun x => ((∫ v in innerBall n I W, f x v)/((2*Real.pi:ℝ):ℂ)^I.card).re)
      (innerBall n I H) := (h.integral_prod_left.div_const _).re
  exact hi.mono_set Set.inter_subset_right

theorem symbol_split (n : ℕ) [NeZero n] (H W : ℝ) (z : Vec p)
    (f g : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ)
    (cf : ∀ u, Continuous (Function.uncurry (f u)))
    (cg : ∀ u, Continuous (Function.uncurry (g u))) :
    symbolMass n I z H W (fun u x v => f u x v + g u x v) =
      symbolMass n I z H W f + symbolMass n I z H W g := by
  unfold symbolMass
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro u _
  refine Eq.trans ?_ (integral_add (symbol_integrable (cf u) z n H W)
    (symbol_integrable (cg u) z n H W))
  apply integral_congr_ae
  filter_upwards with x
  have fi : Continuous (f u x) := (cf u).comp (continuous_const.prodMk continuous_id)
  have gi : Continuous (g u x) := (cg u).comp (continuous_const.prodMk continuous_id)
  have co := Tiles.Inner.compact_ball n I W
  rw [integral_add (fi.continuousOn.integrableOn_compact co)
    (gi.continuousOn.integrableOn_compact co),add_div,Complex.add_re]

theorem symbol_add (n : ℕ) [NeZero n] (P : RowLaw p) (F : Mat p)
    (q a κ H W : ℝ) (I : Finset (Fin p)) (z : Vec p) :
    symbolMass n I z H W (RefWave n P F q a I κ) =
      symbolMass n I z H W (gaussianWave P I κ) + symbolMass n I z H W (popWave n P F q a I κ) := by
  exact symbol_split n H W z (gaussianWave P I κ) (popWave n P F q a I κ)
    (gaussianWave_cont P I κ) (popWave_cont n P F q a I κ)

theorem symbol_target (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (loc : Location n p q T) (cen : Tilt.Central n (rowsOf F) q η T a)
    (ne : I.Nonempty) (io : I.card ≤ order n p) (cz : ℝ)
    (ce : cz = cut n (rowsOf F) q (a - tally n (popJet P n F q a)))
    (bd : ∀ u, Tiles.Inversion.Decay n A (popWave n P F q a I κ u) ∧
      Tiles.Inversion.Decay n A (gaussianWave P I κ u))
    (tr : ∀ {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)}, I.Nonempty →
      ∀ (z : Vec p) (jet : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ),
      (∀ u, Continuous (Function.uncurry (jet u))) →
      (∀ u x v, ‖jet u x v‖ ≤ exp (A*((I.card:ℝ)*Dsize n p) -
        √(I.card:ℝ)*√(Dsize n p)*len I x - √(I.card:ℝ)*√(Dsize n p)*len I v)) →
      |symbolMass n I z H W jet - fullMass I z jet| ≤ exp (-blockExponent n p I.card T κ)/16) :
    |symbolMass n I (fun _=>cz) H W (gaussianWave P I κ) +
      symbolMass n I (fun _=>cut n (rowsOf F) q a) H W (popWave n P F q a I κ) -
      popApprox P n F q a I| ≤ exp (-blockExponent n p I.card T κ)/8 := by
  have bg := tr (n:=n) ne (fun _ => cz) _ (gaussianWave_cont P I κ) (fun u => (bd u).2)
  have bp := tr (n:=n) ne (fun _ => cut n (rowsOf F) q a) _ (popWave_cont n P F q a I κ)
    (fun u => (bd u).1)
  rw [ce,diagonal_mass n kp law fac loc.sp.le] at bg
  rw [popJet_mass kp law fac cen ne io] at bp
  rw [ce,popApprox,addJet,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add bg bp).trans_eq (by ring))


end HD44.Six.Counts.SparseRank.Pop
