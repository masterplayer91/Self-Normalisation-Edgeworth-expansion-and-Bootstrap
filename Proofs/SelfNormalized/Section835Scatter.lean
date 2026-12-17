import SelfNormalized.Section835Weighted
import SelfNormalized.Section835Hoeffding
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

open Base
variable {ν : ProbabilityMeasure ℝ}
def scatterMean (x : Rows n p) (j : Fin p) :=
  ∑ i, (centered x i j)^2/(n:ℝ)

def scatterScale (B : ℝ) (x : Rows n p) (j : Fin p) :=
  1/(n:ℝ) + ∑ i, ((B^2+1)*((centered x i j)^2/(n:ℝ)))^2

theorem scatter_one [NeZero n] (wt : boundedWeights ν B) (dp : 0 < D)
    (x : Rows n p) (j : Fin p) :
    (sample ν n).real {w | 6*√(D*scatterScale B x j) ≤
        |squares x w j - scatterMean x j|} ≤ 2*exp (-9*D) := by
  let h := fun i => (centered x i j)^2/(n:ℝ)
  let f := fun i (z : ℝ) => (z^2-1)*h i
  let b := fun i => (B^2+1)*h i
  have fm (i) : Measurable (f i) := by unfold f;fun_prop
  have fb (i) : ∀ᵐ z ∂(ν:Measure ℝ), |f i z| ≤ b i := by
    filter_upwards [wt.2.2] with z hz
    have l := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at l
    have hh : 0 ≤ h i := by unfold h;positivity
    unfold f b
    rw [abs_mul,abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by nlinarith,by linarith⟩) hh
  have fz (i) : (∫ z, f i z ∂(ν:Measure ℝ)) = 0 := by
    have it : Integrable (fun z => z^2) (ν:Measure ℝ) := by
      refine (integrable_const (B^2)).mono' (measurable_id.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [wt.2.2] with z e
      simpa using pow_le_pow_left₀ (abs_nonneg _) e 2
    unfold f
    rw [integral_mul_const,integral_sub it (integrable_const _),wt.2.1,integral_const,
       measureReal_univ_eq_one,one_smul,sub_self,zero_mul]
  have eq (w : Fin n → ℝ) : squares x w j - scatterMean x j = ∑ i,f i (w i) := by
    unfold squares scatterMean f h draw weighted
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have vp : 0 < scatterScale B x j :=
    add_pos_of_pos_of_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  simp_rw [eq]
  exact product_tail ν f b fm fb fz vp (le_add_of_nonneg_left (by positivity)) dp

def scatterBad (D B : ℝ) (x : Rows n p) : Set (Fin n → ℝ) :=
  {w | ∃ j, 6*√(D*scatterScale B x j) ≤ |squares x w j - scatterMean x j|}

theorem scatter_all [NeZero n] (wt : boundedWeights ν B) (dp : 0 < D)
    (x : Rows n p) :
    (sample ν n).real (scatterBad D B x) ≤ (p:ℝ)*(2*exp (-9*D)) := by
  unfold scatterBad
  rw [Set.setOf_exists]
  refine (measureReal_iUnion_fintype_le _).trans
    ((sum_le_sum (fun j _ => scatter_one wt dp x j)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem scatter_control {x : Rows n p} {w : Fin n → ℝ} (dp : 0 < D)
    (ok : w ∉ scatterBad D B x) (j : Fin p) :
    D^2*(squares x w j - 1)^2 ≤
      2*D^2*(scatterMean x j-1)^2 + 72*D^3*scatterScale B x j := by
  have h : |squares x w j - scatterMean x j| < 6*√(D*scatterScale B x j) :=
    lt_of_not_ge (fun e => ok ⟨j,e⟩)
  have hn : 0 ≤ scatterScale B x j := by unfold scatterScale;positivity
  have e := pow_le_pow_left₀ (abs_nonneg _) h.le 2
  rw [sq_abs,mul_pow,sq_sqrt (by positivity)] at e
  have a : (squares x w j-1)^2 ≤
      2*(scatterMean x j-1)^2 + 72*D*scatterScale B x j := by
    nlinarith only [e,sq_nonneg (squares x w j-2*scatterMean x j+1)]
  exact (mul_le_mul_of_nonneg_left a (sq_nonneg D)).trans_eq (by ring)
#print axioms scatter_all
#print axioms scatter_control
end OrdinaryWildThreeHalves.Calibration.Endpoints
