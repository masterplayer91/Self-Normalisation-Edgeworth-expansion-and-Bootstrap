import HD44.XFLight
import HD44.XDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Osc Osc.Retain
open Uniform.Cubic (On len extendI)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace Annulus
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {b ρ M K κ E G L N A B t u a C q c T R H : ℝ}
variable {I : Finset (Fin p)} {θ z s : Vec p}
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {f g : Ω → ℂ}

open Correction Osc.Cubic.Observed
open Uniform.Cubic (cutoff_log small_order scale_sq signDir pair outside)
variable {U : ℝ}
variable {d : Vec p} {F : Fin p → Osc.Cubic p} {v : I → ℝ}

variable [Fintype ι]
lemma cast_bdd {h : Ω → ℝ} (b : BD h) : Bdd (fun x => (h x:ℂ)) := by
  obtain ⟨c,cn,cb⟩ := b.cap
  exact ⟨b.m.complex_ofReal,c,cn,fun x => by simpa using cb x⟩

lemma real_bd (bf : Bdd f) : BD (fun x => (f x).re) := by
  obtain ⟨c,cn,cb⟩ := bf.cap
  exact ⟨Complex.continuous_re.measurable.comp bf.m,c,cn,fun x => (Complex.abs_re_le_norm _).trans (cb x)⟩

lemma imag_bd (bf : Bdd f) : BD (fun x => (f x).im) := by
  obtain ⟨c,cn,cb⟩ := bf.cap
  exact ⟨Complex.continuous_im.measurable.comp bf.m,c,cn,fun x => (Complex.abs_im_le_norm _).trans (cb x)⟩

theorem one_wave (law : Laws P M κ K b ρ) (mn : 0 ≤ M)
    (lg : 2 ≤ logInv n p) (ko : I.card ≤ order n p)
    (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (ln : 0 ≤ L)
    (rs : goalRate n p < tiltLimit (4*L))
    (up : 3 ≤ U) (r : ι → Slot p) (a : ι → ℂ)
    (count : (Fintype.card ι:ℝ) ≤ 3*(U+2)*((I.card:ℝ)*Dsize n p))
    (cb : ∀ i, ‖a i‖ ≤ reserve U)
    (small : price M K L*((I.card:ℝ)*Dsize n p)/n ≤ 1)
    (deficit : A ≤ 1 - ‖∫ x, Complex.exp ((Retain.score n d x : ℂ)*Complex.I)
        ∂(P:Measure (Vec p))‖^2) :
    ‖∫ x, Complex.exp ((Retain.score n d x : ℂ)*Complex.I) *
      Complex.exp ((Retain.score n θ x:ℂ) + ∑ i, a i * (centeredSlot P n (r i) x:ℂ))
        ∂(P:Measure (Vec p))‖ ≤
      exp (9*(2*(price M K L*((I.card:ℝ)*Dsize n p)/n))-A/4) := by
  have bf := ((cast_bdd (score_bdd n d)).mul (Bdd.const Complex.I)).ex
  have bg := (cast_bdd (score_bdd n θ)).add (Bdd.sum
    (fun i => (Bdd.const (a i)).mul (cast_bdd (bd_slot P n (r i)))) univ)
  refine avg_phase bf bg (fun x => Complex.norm_exp_ofReal_mul_I _) (real_bd bg) (imag_bd bg)
    ?_ ?_ deficit
  · simpa using light_many law mn lg ko ht tp ln rs up r (fun i => (a i).re) count
      (fun i => (Complex.abs_re_le_norm _).trans (cb i)) small
  · have h : On (fun _ => (0:ℝ)) I := fun _ _ => rfl
    have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
    have t : ∑ _j : Fin p,(0:ℝ)^2 ≤ L*((I.card:ℝ)*Dsize n p) := by simp; positivity
    simpa [Retain.score] using light_many law mn lg ko h t ln rs up r (fun i => (a i).im)
      count (fun i => (Complex.abs_im_le_norm _).trans (cb i)) small

end Annulus
end HD44.Six.Counts.SparseRank.Pop
