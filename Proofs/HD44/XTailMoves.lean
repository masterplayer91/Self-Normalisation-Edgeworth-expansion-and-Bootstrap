import HD44.XTailMass
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ComplexConjugate
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Uniform.Cubic (selectSigns select_abs On extendI gau len scaleB orthant blur_lower)
open Osc.Cubic.Observed (polynomials)
open TrialPoly (innerBall ball_meas)
open Tiles (spatialScale frequencyBill ballLoss)

set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {C M L G K H B A κ σ R T b ρ J q a c : ℝ}
variable {I : Finset (Fin p)} {x : I → ℝ} {f : Fin p → Osc.Cubic p} {Y : Faces n p}
variable {z : Vec p} {D : Set (Rows n p)}

variable {η : ℝ} {t : Vec p} {F : Mat p}

open Winner (dot freq)
open Tilt.Jet (Controlled massFactor massFactor_nn)
open TrialPoly (levelFloor level_pos location_lower)
variable {y s : Vec p} {h : ℝ}

open Osc.Retain
open Uniform.Cubic (signDir prefactor outside outside_meas)
variable {U E N r W Z : ℝ} {u : I → Bool} {v : I → ℝ}

open Tiles (symbolMass fullMass)
variable {Z₀ : ℝ}


theorem symbol_move {g : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ}
    (h : ∀ u, |(∫ x in Uniform.Cubic.orthant I z ∩ innerBall n I H,
        Tiles.Inversion.cut n W (g u) x) -
      ∫ x in Uniform.Cubic.orthant I y ∩ innerBall n I H,
        Tiles.Inversion.cut n W (g u) x| ≤ A ^ I.card * goalRate n p * joint (table F q) I) :
    |symbolMass n I z H W g - symbolMass n I y H W g| ≤
      (2*A)^I.card * (goalRate n p * joint (table F q) I) := by
  unfold symbolMass
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun u _ => h u)).trans_eq ?_)
  simp_rw [mul_assoc (A^I.card)]
  exact population_signs ..

def movePrice (Z B T κ : ℝ) := 2*shiftPrice (refPrice Z κ) (B+2) 0 T κ

theorem movePrice_nn (Z B T κ : ℝ) : 0 ≤ movePrice Z B T κ :=
  mul_nonneg (by norm_num) (shiftPrice_nn (refPrice_nn ..) ..)

theorem reference_move (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (loc : Location n p q T) (ne : I.Nonempty) (core : CoreBounds P n F q a U κ Z H W I)
    (hy : ∀ i ∈ I, q ≤ y i) (hz : ∀ i ∈ I, q*|z i-y i| ≤ B * goalRate n p)
    (bn : 0 ≤ B) (bs : B * goalRate n p ≤ 1)
    (side : r = 2*blurWidth n p I.card q ∨ r = -(2*blurWidth n p I.card q))
    (rq : |r| * q ≤ 1) :
    |symbolMass n I (fun i => z i + r) H W (RefWave n P F q a I κ) -
      symbolMass n I y H W (RefWave n P F q a I κ)| ≤
      movePrice Z B T κ ^ I.card * (goalRate n p * joint (table F q) I) := by
  apply symbol_move
  intro u
  have b := reference_bound kp law ne loc.small core u
  exact shifted_integrals kp law fac loc ne u hy hz bn bs side rq
    (integral_cut_int kp law fac u (reference_cont ..) b)
    (ball_meas ..) (refPrice_nn ..) b

def jetPrice (Z C T κ : ℝ) :=
  2*((exp Z * √(Real.pi/(κ/4))) * shellPrice 0 T κ * C)

theorem jetPrice_nn (cn : 0 ≤ C) (Z T κ : ℝ) : 0 ≤ jetPrice Z C T κ := by
  have p := shellPrice_pos 0 T κ
  unfold jetPrice
  positivity

theorem correction_move (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (loc : Location n p q T) (ne : I.Nonempty) (core : CoreBounds P n F q a U κ Z H W I)
    (hy : ∀ i ∈ I, q ≤ y i) (hz : ∀ i ∈ I, q*|z i-y i| ≤ C * eps n p^2)
    (cn : 1 ≤ C) (cs : C * eps n p^2 ≤ 1) :
    |symbolMass n I z H W (popWave n P F q a I κ) -
      symbolMass n I y H W (popWave n P F q a I κ)| ≤
      jetPrice Z C T κ ^ I.card * (goalRate n p * joint (table F q) I) := by
  let h := C * eps n p^2 / q
  have qp := loc.sp
  have cp := zero_lt_one.trans_le cn
  have hn : 0 ≤ h := by unfold h; positivity
  have he : q*h = C * eps n p^2 := mul_div_cancel₀ _ qp.ne'
  have hq : q*h ≤ 2 := he.le.trans (cs.trans (by norm_num))
  have zy (i) (hi : i ∈ I) : |z i-y i| ≤ h :=
    (le_div_iff₀ qp).mpr ((mul_comm _ _).le.trans (hz i hi))
  have cy : ∀ i ∈ I, q - 0/q ≤ y i := by simpa only [zero_div,sub_zero] using hy
  apply symbol_move
  intro u
  have b := probe_bound kp law core u
  have fi := integral_cut_int kp law fac u (popWave_cont ..) b
  have gi := envelope_integrable kp law fac u
  have step := Tiles.compare_shift fi gi (ball_meas ..) (fun _ => exp_nonneg _) hn zy
    (by positivity : 0 ≤ (exp Z * √(Real.pi/(κ/4)))^I.card * eps n p^2) b
  have sh := envelope_shell kp law fac loc ne u cy hn hq
  have jn : 0 ≤ joint (table F q) I := by rw [joint_eq]; exact measureReal_nonneg
  have sn := shellPrice_pos 0 T κ
  have gn := goal_pos (n:=n) (p:=p)
  refine step.trans ((mul_le_mul_of_nonneg_left sh (by positivity)).trans ?_)
  rw [he]
  conv_rhs => rw [mul_pow,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_self_pow₀ cn ne.card_pos.ne') (by positivity))
    gn.le) jn)
  rw [←eps_sq]
  ring_nf
  exact le_rfl

end HD44.Six.Counts.SparseRank.Pop
