import HD44.WXEnvelopeDef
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
theorem freq_le {D : ℝ} (ht : On θ I) (ss : ∀ r, |s r|=1)
    (bd : ∀ r, |θ r| ≤ D*√(Dsize n p)) (Y : Rows n p) (i : Fin n) :
    |Uniform.Cubic.frequency Y (signDir s θ) 1 i| ≤
      D * ∑ r ∈ I,mu n p * |trim Y i r| := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have dx := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have eq : ∑ r ∈ I,signDir s θ r * trim Y i r = ∑ r,signDir s θ r * trim Y i r := by
    apply sum_subset (subset_univ _)
    intro r _ hr
    simp [signDir,ht r hr]
  rw [Uniform.Cubic.frequency,Uniform.Cubic.project,←eq,mul_sum,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/√(n:ℝ)),abs_mul,
    signDir,abs_mul,ss,mul_one]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (bd r) (abs_nonneg _))
    (by positivity : 0 ≤ (1:ℝ)/√(n:ℝ))).trans_eq ?_
  rw [mu,Real.sqrt_div dx.le]
  ring

theorem theta_le (ne : I.Nonempty) (ln : 0 ≤ L)
    (tp : ∑ r,θ r^2 ≤ L*((I.card:ℝ)*Dsize n p)) (r : Fin p) :
    |θ r| ≤ ((L+1)*I.card)*√(Dsize n p) := by
  have ku : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have dn := zero_le_one.trans (size_lb (n:=n) (p:=p))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt dn,mul_pow]
  refine ((single_le_sum (f:=fun j => θ j^2) (fun _ _ => sq_nonneg _) (mem_univ r)).trans tp).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by nlinarith only [sq_nonneg L,ln])
    (le_self_pow₀ ku (by decide)) (by positivity) (by positivity)) dn

theorem v_le (ne : I.Nonempty) (hn : 0 ≤ H)
    (hv : v ∈ innerBall n I H) (r : Fin p) :
    |extendI I v r| ≤ (H*I.card)*√(Dsize n p) := by
  have ku : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have l : |extendI I v r| ≤ len I v := by
    unfold len
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact single_le_sum (f:=fun j => extendI I v j ^2) (fun _ _ => sq_nonneg _) (mem_univ r)
  have h : √(I.card:ℝ) ≤ I.card := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,le_self_pow₀ ku (by decide)⟩
  exact (l.trans hv).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hn) (by positivity))
end EnvelopeDir

theorem row_amp (ne : I.Nonempty) (ln : 0 ≤ L) (hn : 0 ≤ H) (ht : On θ I)
    (tp : ∑ r,θ r^2 ≤ L*((I.card:ℝ)*Dsize n p)) (ss : ∀ r,|s r| = 1)
    (hv : v ∈ innerBall n I H) (Y : Rows n p) (j : ι → Coord p) (i : Fin n) :
    4*‖amp Y I s θ v i‖ ≤ rowEnvelope Y I j L H i := by
  have mp := mu_pos (n:=n) (p:=p)
  let a := ∑ r ∈ I,mu n p * |trim Y i r|
  have an : 0 ≤ a := by unfold a;positivity
  have f := EnvelopeDir.freq_le ht ss (EnvelopeDir.theta_le ne ln tp) Y i
  have h := EnvelopeDir.freq_le (I:=I) (θ:=extendI I v)
    (fun r hr => by simp [extendI,hr]) ss (EnvelopeDir.v_le ne hn hv) Y i
  have b : ‖amp Y I s θ v i‖ ≤ (L+1+H)*I.card*a := by
    unfold amp Uniform.Cubic.pair
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    unfold a
    linarith only [f,h]
  refine (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  unfold rowEnvelope
  rw [←mul_assoc,←mul_assoc]
  apply mul_le_mul _ _ an (by positivity)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  · exact ((le_add_of_nonneg_left mp.le).trans (le_add_of_nonneg_right
      (by positivity))).trans (le_add_of_nonneg_right (by positivity))

end HD44.Six.Counts.SparseRank.Tiles
