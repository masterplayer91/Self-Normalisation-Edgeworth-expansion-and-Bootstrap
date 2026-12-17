import SelfNormalized.Section817PopDouble

/-! Reapply the two-term estimate to the replicated row law. The Gaussian
terms factor, while reflection kills the first correction even for skew rows.
This is uniform over the deterministic radii. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.WildCube.Replica
open Experiments Specification EmpiricalCube
open OrdinaryWildThreeHalves (logSize)

variable {n p m : ℕ} {P : RowLaw p} {ν : ProbabilityMeasure ℝ} {B η β M κ K b ρ : ℝ}
set_option maxHeartbeats 2000000

theorem pair_moment {q : ℝ} (qp:0≤q) (mom : momentBound P q M) (hm : matching ν B) (mp : 0 ≤ M) :
    momentBound (pairLaw P ν) q (M*B^q) := by
  have bd := hm.2.1
  have wi : Integrable (fun w : ℝ => |w|^q) (ν : Measure ℝ) := by
    apply (integrable_const (μ:=(ν : Measure ℝ)) (B^q)).mono'
      (show Measurable (fun w : ℝ => |w|^q) by fun_prop).aestronglyMeasurable
    filter_upwards [bd] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |w|^q)]
    exact Real.rpow_le_rpow (abs_nonneg _) hw qp
  have wb : (∫ w : ℝ, |w|^q ∂(ν : Measure ℝ)) ≤ B^q := by
    have eq := integral_mono_ae wi (integrable_const (μ:=(ν : Measure ℝ)) (B^q))
      (by filter_upwards [bd] with w hw; exact Real.rpow_le_rpow (abs_nonneg _) hw qp)
    simpa using eq
  have input := mom
  intro i
  have mh : Measurable (fun y : Vec (p+p) => |y i|^q) := by fun_prop
  change Integrable _ ((pairBase P ν).map join) ∧ (∫ y, _ ∂(pairBase P ν).map join) ≤ _
  rw [integrable_map_measure mh.aestronglyMeasurable join_meas.aemeasurable,
      integral_map join_meas.aemeasurable mh.aestronglyMeasurable]
  have pos := integral_nonneg (f:=fun w : ℝ => |w|^q) (μ:=(ν : Measure ℝ)) (fun w => show 0 ≤ |w|^q by positivity)
  have w1 : Integrable (fun w : ℝ × ℝ => |w.1|^q) (BiWeight ν) := by
    simpa only [mul_one] using wi.mul_prod (integrable_const (μ:=(ν : Measure ℝ)) (1:ℝ))
  have w2 : Integrable (fun w : ℝ × ℝ => |w.2|^q) (BiWeight ν) := by
    simpa only [one_mul] using (integrable_const (μ:=(ν : Measure ℝ)) (1:ℝ)).mul_prod wi
  induction i using Fin.addCases with
  | left k =>
    simp only [Function.comp_def,join,Fin.append_left,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),pairBase]
    refine ⟨(input k).1.mul_prod w1,?_⟩
    rw [integral_prod_mul (fun x : Vec p => |x k|^q) (fun w : ℝ × ℝ => |w.1|^q),
        integral_fun_fst (fun w : ℝ => |w|^q),measureReal_univ_eq_one,one_smul]
    exact mul_le_mul (input k).2 wb pos mp
  | right k =>
    simp only [Function.comp_def,join,Fin.append_right,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),pairBase]
    refine ⟨(input k).1.mul_prod w2,?_⟩
    rw [integral_prod_mul (fun x : Vec p => |x k|^q) (fun w : ℝ × ℝ => |w.2|^q),
        integral_fun_snd (fun w : ℝ => |w|^q),measureReal_univ_eq_one,one_smul]
    exact mul_le_mul (input k).2 wb pos mp

theorem twice_dim_ell [NeZero n] [NeZero p] : (ell (p+p))^3/n ≤ 8*((logSize n p)^3/n) := by
  have lp := log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast NeZero.pos p)
  have ln := log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast NeZero.pos n)
  have dp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have l : ell (p+p) ≤ 2*ell p := by
    unfold ell
    rw [Nat.cast_add,← two_mul,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) dp.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have pos : 0 ≤ ell (p+p) := by
    unfold ell
    have h : 1 ≤ ((p+p:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ p+p from by have := NeZero.pos p; omega)
    linarith [log_nonneg h]
  have ll : ell (p+p) ≤ 2*logSize n p := l.trans (by unfold ell logSize;linarith)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [pow_le_pow_left₀ pos ll 3]

theorem pair_rate_margin {ε U:ℝ} (ep:0<ε) (un:0≤U) (h : Parameters ν B η β M κ K b ρ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P → momentBound P (4+ε) U →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) →
    PairEstimate ν P n A (C * ((logSize n p)^3/n)) := by
  obtain ⟨d,dp,du,drv⟩ := damping_exists h.weights.1
  have d0 : 0 ≤ 1-d*(1-ρ) := by
    linarith only [mul_le_mul_of_nonneg_right du (sub_nonneg.mpr h.gap_hi.le),h.gap_lo]
  have d1 : 1-d*(1-ρ) < 1 := sub_lt_self _ (mul_pos dp (sub_pos.mpr h.gap_hi))
  obtain ⟨C,S,cp,sp,pop⟩ := OrdinaryWildThreeHalves.Section811.Bridge.logfree_rect ep (mul_nonneg un (show 0 ≤ B^(4+ε:ℝ) by
    obtain ⟨_,hw⟩ := h.weights.2.1.exists
    exact Real.rpow_nonneg ((abs_nonneg _).trans hw) _))
    h.lower (h.lower.trans_le h.ordered) (mul_pos (show (0:ℝ)<2 by norm_num) h.freq_pos) d0 d1
  refine ⟨C*8,S,by positivity,sp,?_⟩
  intro n p _ _ P A data extra fac E T e t
  letI : NeZero (p+p) := ⟨by have := NeZero.pos p; omega⟩
  have joint : Data S (M*B^4) κ K (2*b) (1-d*(1-ρ)) n (pairLaw P ν) :=
    ⟨pair_standard data.std h.weights,pair_fourth data.fourth h.weights h.moment,
      pair_spectrum data.spectrum h.weights,pair_gap dp drv h.freq_pos data.gap⟩
  have res := pop n (p+p) (pairLaw P ν) (twin A) joint.std
    (pair_moment (by positivity) extra h.weights un) joint.spectrum (twin_factor h.weights fac)
    joint.gap _ (tensor_test e t).rect
  rw [raw_expansion _ _ _ (tensor_test e t),G_tensor A e t] at res
  rw [(raw_product n P ν e t).2]
  exact res.trans ((mul_le_mul_of_nonneg_left twice_dim_ell cp.le).trans_eq (mul_assoc _ _ _).symm)

end SelfNormalized.WildCube.Replica
