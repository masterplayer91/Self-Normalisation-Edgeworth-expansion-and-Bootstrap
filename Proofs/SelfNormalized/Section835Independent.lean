import SelfNormalized.Section833Average
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

open Base ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω]

theorem exp_center (P : ProbabilityMeasure Ω) (f : Ω → ℝ) (fm : Measurable f)
    (fb : ∀ᵐ z ∂(P : Measure Ω), |f z| ≤ B) (zero : (∫ z,f z ∂(P : Measure Ω)) = 0)
    (small : |s| *B ≤ 1) :
    Integrable (fun z => exp (s*f z)) (P : Measure Ω) ∧
      (∫ z,exp (s*f z) ∂(P : Measure Ω)) ≤ exp (B^2*s^2) := by
  let μ : Measure Ω := P
  have fi : Integrable f μ := (integrable_const B).mono' fm.aestronglyMeasurable fb
  have ei : Integrable (fun z => exp (s*f z)) μ := by
    refine (integrable_const (exp 1)).mono'
      (measurable_const.mul fm).exp.aestronglyMeasurable ?_
    filter_upwards [fb] with z hz
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    apply exp_le_exp.mpr
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans small
  have mid : Integrable (fun x => 1+s*f x) μ := (integrable_const _).add (fi.const_mul s)
  have pt : ∀ᵐ z ∂μ, exp (s*f z) ≤ 1+s*f z+B^2*s^2 := by
    filter_upwards [fb] with z hz
    have a : |s*f z| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans small
    have b := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le a)
    have w := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at w
    nlinarith only [b,mul_le_mul_of_nonneg_left w (sq_nonneg s)]
  have h := integral_mono_ae ei (mid.add (integrable_const _)) pt
  change (∫ z, f z ∂μ) = 0 at zero
  simp only [Pi.add_apply] at h
  rw [integral_add mid (integrable_const _),integral_add (integrable_const _) (fi.const_mul s),
    integral_const_mul,zero,mul_zero,add_zero,integral_const,integral_const] at h
  simp only [measureReal_univ_eq_one,one_smul] at h
  exact ⟨ei,h.trans ((add_comm ..).le.trans (Real.add_one_le_exp _))⟩

/-- Independent bounded row functions, allowing each row a different
fixed coefficient. Only an almost sure bound is needed. -/
theorem independent_tail (P : ProbabilityMeasure Ω) (f : Fin n → Ω → ℝ)
    (fm : ∀ i, Measurable (f i)) (fb : ∀ i, ∀ᵐ z ∂(P : Measure Ω), |f i z| ≤ B)
    (zero : ∀ i,(∫ z, f i z ∂(P : Measure Ω)) = 0)
    {d : ℝ} (bp : 0 < B) (dp : 0 < d) (db : d ≤ 2*B) :
    (sample P n).real {x | (n:ℝ)*d ≤ |∑ i,f i (x i)|} ≤ 2*exp (-(n:ℝ)*d^2/(4*B^2)) := by
  let T := fun x : Fin n → Ω => ∑ i, f i (x i)
  let S := sample P n
  have prod (s : ℝ) : mgf T S s = ∏ i, ∫ z, exp (s*f i z) ∂(P:Measure Ω) := by
    let ms : ∀ _ : Fin n, MeasureSpace Ω := fun _ => ⟨(P:Measure Ω)⟩
    let sf : ∀ i, SigmaFinite (ms i).volume := fun _ => inferInstanceAs (SigmaFinite (P:Measure Ω))
    simp only [mgf,T,mul_sum,Real.exp_sum]
    exact @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => Ω) (fun i z => exp (s*f i z)) ms sf
  have bd (s : ℝ) (hs : |s| *B ≤ 1) : mgf T S s ≤ exp ((n:ℝ)*(B^2*s^2)) := by
    rw [prod,Real.exp_nat_mul]
    have k := prod_le_prod (s:=univ)
      (fun i _ => integral_nonneg (μ:=(P:Measure Ω)) (fun z => (exp_pos (s*f i z)).le))
      (fun i _ => (exp_center P _ (fm i) (fb i) (zero i) hs).2)
    simpa only [prod_const,card_univ,Fintype.card_fin] using k
  have int (s : ℝ) (hs : |s| *B ≤ 1) : Integrable (fun x => exp (s*T x)) S := by
    apply mgf_pos_iff.mp
    rw [prod]
    exact prod_pos fun i _ => integral_exp_pos (exp_center P _ (fm i) (fb i) (zero i) hs).1
  let s := d/(2*B^2)
  have sp : 0<s := by unfold s;positivity
  have b1 : |s| *B ≤ 1 := by
    rw [abs_of_pos sp]
    unfold s; rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right db bp.le]
  have b2 : |-s| *B ≤ 1 := by rw [abs_neg];exact b1
  have top := (measure_ge_le_exp_mul_mgf (μ:=S) (X:=T) ((n:ℝ)*d) sp.le (int s b1)).trans
    (mul_le_mul_of_nonneg_left (bd s b1) (exp_nonneg _))
  have bot := (measure_le_le_exp_mul_mgf (μ:=S) (X:=T) (-(n:ℝ)*d) (neg_nonpos.mpr sp.le) (int (-s) b2)).trans
    (mul_le_mul_of_nonneg_left (bd (-s) b2) (exp_nonneg _))
  rw [←Real.exp_add,show -s*((n:ℝ)*d)+(n:ℝ)*(B^2*s^2)= -(n:ℝ)*d^2/(4*B^2) by unfold s;field_simp;ring] at top
  rw [←Real.exp_add,show -(-s)*(-(n:ℝ)*d)+(n:ℝ)*(B^2*(-s)^2)= -(n:ℝ)*d^2/(4*B^2) by unfold s;field_simp;ring] at bot
  have incl : {x | (n:ℝ)*d ≤ |T x|} ⊆ {x| (n:ℝ)*d≤T x} ∪ {x|T x≤ -(n:ℝ)*d} := by
    intro x hx
    change (n:ℝ)*d ≤ |T x| at hx
    rcases le_total 0 (T x) with h|h
    · rw [abs_of_nonneg h] at hx;exact Or.inl hx
    · rw [abs_of_nonpos h] at hx;exact Or.inr (by change T x ≤ _; linarith)
  exact (measureReal_mono (μ:=S) incl).trans ((measureReal_union_le _ _).trans
    ((add_le_add top bot).trans_eq (by ring)))
#print axioms independent_tail
end OrdinaryWildThreeHalves.Calibration.Endpoints
