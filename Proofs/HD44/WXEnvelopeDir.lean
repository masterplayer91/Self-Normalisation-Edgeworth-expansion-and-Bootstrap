import HD44.WXEnvelopeAmp
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor selectSigns)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]

variable {D g : ℝ} {W : Weights p D} {v : I → ℝ}
variable {P : RowLaw p} {j : ι → Coord p}



namespace EnvelopeDir
theorem mark_get (Y : Rows n p) (j : ι → Coord p) (l : Fin (markList Y j).length) :
    ∃ b : ι,(markList Y j).get l = quadMark Y (j b) := by
  have h := List.get_mem (markList Y j) l
  unfold markList at h
  obtain ⟨b,hb⟩ := List.mem_ofFn.mp h
  exact ⟨_,hb.symm⟩

theorem slot_norm (Y : Rows n p) (c : Coord p) (i : Fin n) :
    ‖quadMark Y c i‖ = (mu n p * |trim Y i c.1|)*(mu n p * |trim Y i c.2|) := by
  rw [quadMark,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (sq_nonneg _),abs_mul]
  ring

theorem marks_total {B : ℝ} (Y : Rows n p) (j : ι → Coord p)
    (hj : Fintype.card ι < 4) (z : Fin (markList Y j).length → ℂ)
    (hz : ∀ l, ‖z l‖ ≤ 1) (i : Fin n)
    (hu : ∀ b,mu n p * |trim Y i (j b).1| ≤ B)
    (hv : ∀ b,mu n p * |trim Y i (j b).2| ≤ B)
    (bn : 0 ≤ B) :
    ‖(∑ l,z l • (markList Y j).get l) i‖ ≤ 3*B^2 := by
  have mp := mu_pos (n:=n) (p:=p)
  rw [Finset.sum_apply]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _l : Fin (markList Y j).length,B^2 := by
      refine sum_le_sum fun l _ => ?_
      rw [Pi.smul_apply,norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hz l)).trans ?_
      obtain ⟨b,hb⟩ := mark_get Y j l
      rw [hb,slot_norm,sq]
      exact mul_le_mul (hu b) (hv b) (by positivity) bn
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,markList,List.length_ofFn]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show Fintype.card ι ≤ 3 by omega)) (sq_nonneg _)
end EnvelopeDir

theorem row_marks (ne : I.Nonempty) (ln : 0 ≤ L) (hn : 0 ≤ H)
    (Y : Rows n p) (j : ι → Coord p) (hj : Fintype.card ι < 4)
    (z : Fin (markList Y j).length → ℂ) (hz : ∀ l, ‖z l‖ ≤ 1) (i : Fin n) :
    17*‖(∑ l, z l • (markList Y j).get l) i‖ ≤ (rowEnvelope Y I j L H i)^2 := by
  have mp := mu_pos (n:=n) (p:=p)
  let A := mu n p + ∑ r ∈ I,mu n p * |trim Y i r|
  let B := ∑ b,mu n p * |trim Y i (j b).1|
  let C := ∑ b,mu n p * |trim Y i (j b).2|
  have an : 0 ≤ A := by unfold A; positivity
  have bn : 0 ≤ B := by unfold B; positivity
  have cn : 0 ≤ C := by unfold C; positivity
  have hu (b : ι) : mu n p * |trim Y i (j b).1| ≤ A+B+C :=
    (single_le_sum (f:=fun b => mu n p * |trim Y i (j b).1|)
      (fun _ _ => by positivity) (mem_univ b)).trans
        ((le_add_of_nonneg_left an).trans (le_add_of_nonneg_right cn))
  have hv (b : ι) : mu n p * |trim Y i (j b).2| ≤ A+B+C :=
    (single_le_sum (f:=fun b => mu n p * |trim Y i (j b).2|)
      (fun _ _ => by positivity) (mem_univ b)).trans
        (le_add_of_nonneg_left (add_nonneg an bn))
  have h := EnvelopeDir.marks_total Y j hj z hz i hu hv (by positivity)
  have k : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have g : 100 ≤ 100*(L+1+H)*(I.card:ℝ) :=
    le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 100)
      (by linarith : 1 ≤ L+1+H) |>.trans (le_mul_of_one_le_right (by positivity) k)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 17)).trans ?_
  rw [rowEnvelope,mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((by norm_num : (17:ℝ)*3 ≤ 100^2).trans
      (pow_le_pow_left₀ (by norm_num) g _)) (sq_nonneg _)

end HD44.Six.Counts.SparseRank.Tiles
