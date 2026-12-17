import HD44.XGUniform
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

open Tiles (fullMass GoodMass)
theorem mass_lin3 {f g h : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ}
    (hf : GoodMass n f) (hg : GoodMass n g) (hh : GoodMass n h) (z : Vec p)
    (a b c : ℝ) :
    fullMass I z (fun u x v => (a:ℂ) * f u x v + (b:ℂ) * g u x v - (c:ℂ)*h u x v) =
      a*fullMass I z f + b*fullMass I z g - c*fullMass I z h := by
  let F := ![f,g,h]
  have hF (i : Fin 3) : GoodMass n (F i) := by
    fin_cases i
    · exact hf
    · exact hg
    · exact hh
  have eq := Tiles.mass_linear n univ ![a,b,-c] F (fun i _ => (hF i).1) (fun i _ => (hF i).2) z
  simpa [Fin.sum_univ_succ,F,sub_eq_add_neg,add_assoc] using eq

theorem popWave_good (n : ℕ) [NeZero n] (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (ne : I.Nonempty) (F : Mat p) (q t : ℝ) :
    GoodMass n (popWave n P F q t I κ) :=
  fixed_good n kp law ne (probeScalar_cont n P F q t I κ) (formulaAll n P F q t I κ)

theorem popJet_mass (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (cen : Tilt.Central n (rowsOf F) q η T t) (ne : I.Nonempty)
    (io : I.card ≤ order n p) :
    fullMass I (fun _ => cut n (rowsOf F) q t) (popWave n P F q t I κ) =
      popJet P n F q t I := by
  let μ := (P : Measure (Vec p))
  let z : Vec p := fun _ => cut n (rowsOf F) q t
  let f := fun u x v => gaussianWave P I κ u x v *
    (∫ w, probeScalar4 n P F q t I κ (popDirection n w) u (x,v) ∂μ)
  let g := fun u x v => gaussianWave P I κ u x v *
    (∫ w : Vec p × Vec p, probeScalar33 n P F q t I κ
      (popDirection n w.1) (popDirection n w.2) u (x,v) ∂μ.prod μ)
  have hf : GoodMass n f ∧ fullMass I z f =
      ∫ w, fullMass I z (wave4 n P F q t I κ (popDirection n w)) ∂μ :=
    average_mass (f:=probeScalar4 n P F q t I κ) n kp law ne μ
      (popDirection_meas n p) (Tilt.clip_norm n) (scalar4_cont n P F q t I κ)
      (formula4 n P F q t I κ) z
  have hg : GoodMass n g ∧ fullMass I z g =
      ∫ w : Vec p × Vec p, fullMass I z (wave33 n P F q t I κ
        (popDirection n w.1) (popDirection n w.2)) ∂μ.prod μ :=
    average_mass (f:=fun a : Vec p × Vec p => probeScalar33 n P F q t I κ a.1 a.2)
      n kp law ne (μ.prod μ) (clipPair_meas n p) (clipPair_bound n)
      (scalar33_cont n P F q t I κ) (fun a => formula33 n P F q t I κ a.1 a.2) z
  have hh : GoodMass n (wave22Sigma n P F q t I κ) :=
    fixed_good n kp law ne (scalar22_cont n P F q t I κ) (formula22 n P F q t I κ)
  have eq : popWave n P F q t I κ = fun u x v =>
      (((n:ℝ):ℂ) * f u x v + (((n:ℝ)^2/2:ℝ):ℂ) * g u x v -
        ((1/(n:ℝ):ℝ):ℂ) * wave22Sigma n P F q t I κ u x v) := by
    funext u x v
    simp only [popWave,probeScalar,f,g,wave22Sigma,μ]
    push_cast
    ring
  rw [eq,mass_lin3 hf.1 hg.1 hh z,hf.2,hg.2]
  simp only [z,μ,popJet,cancel22 kp law fac cen ne,fourth_mass kp law fac cen ne io,
    paired_mass kp law fac cen ne io,mul_zero,sub_zero]

end HD44.Six.Counts.SparseRank.Pop
