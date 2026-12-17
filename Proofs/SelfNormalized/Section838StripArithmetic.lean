import SelfNormalized.Section838StripExp
import SelfNormalized.Section838StripBad
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 820000

theorem margin_bound (sn : 0 ≤ s) (kn : 0 ≤ K) (sc : s ≤ K*densityScale p) :
    1+s*margin p s ≤ 2+2*K := by
  let q := densityScale p
  have qp : 0 < q := by unfold q densityScale; positivity
  rw [show margin p s = 1/q+√(2*(1/q)/(1+s)) by unfold margin;rw [abs_of_nonneg sn]]
  have a : s*(1/q) ≤ K := by rw [←div_eq_mul_one_div];exact (div_le_iff₀ qp).mpr sc
  have b : s*√(2*(1/q)/(1+s)) ≤ 1+K := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity : 0 ≤ 2*(1/q)/(1+s))]
    have u : s^2*(2*(1/q)/(1+s)) ≤ 2*K := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 1+s)]
      linarith only [kn,mul_le_mul_of_nonneg_left a sn]
    linarith only [u,sq_nonneg K]
  rw [mul_add s]
  linarith only [a,b]

theorem margin_small (hs : 3 ≤ s) : margin p s ≤ s := by
  have qp : 1 ≤ densityScale p := le_add_of_nonneg_right (sqrt_nonneg _)
  have a := (div_le_one (zero_lt_one.trans_le qp)).mpr qp
  have b : √(2*(1/densityScale p)/(1+|s|)) ≤ 1 := by
    refine sqrt_le_iff.mpr ⟨by norm_num,?_⟩
    apply (div_le_iff₀ (by positivity : 0 < 1+|s|)).mpr
    linarith only [le_abs_self s,hs,a]
  unfold margin
  linarith only [a,b,hs]

theorem union_exp [NeZero n] [NeZero p] (mn : 0 ≤ M) (sp : 0 < s)
    (ss : s ≤ L*√(logSize n p))
    (room : 4*(1+M)*L^4*(logSize n p)^3 ≤ n) :
    (p:ℝ)*exp (-(n:ℝ)*(1/s^2)^2/(4*(1+M))) ≤ logSize n p ^3/n := by
  let D := logSize n p
  have dp : 1 ≤ D := logSize_ge_one n p
  have dn := zero_le_one.trans dp
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have a : s^4 ≤ L^4*D^2 := by
    have h := pow_le_pow_left₀ sp.le ss 4
    change s^4 ≤ (L*√D)^4 at h
    rwa [mul_pow,show (√D)^4=D^2 by rw [show 4=2*2 by decide,pow_mul,sq_sqrt dn]] at h
  have price : D*(4*(1+M)*s^4) ≤ n := by
    calc
      _ = D*(4*(1+M))*s^4 := by ring
      _ ≤ D*(4*(1+M))*(L^4*D^2) := mul_le_mul_of_nonneg_left a (by positivity)
      _ = 4*(1+M)*L^4*D^3 := by ring
      _ ≤ _ := room
  have e : -(n:ℝ)*(1/s^2)^2/(4*(1+M)) ≤ -(log n+log p) := by
    rw [show -(n:ℝ)*(1/s^2)^2/(4*(1+M)) = -((n:ℝ)/(4*(1+M)*s^4)) by
        field_simp [sp.ne',show 1+M ≠ 0 by positivity];ring_nf <;> simp]
    apply neg_le_neg
    apply (le_trans _ ((le_div_iff₀ (by positivity : 0 < 4*(1+M)*s^4)).mpr price))
    unfold D logSize;linarith
  apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr e) pp.le).trans
  rw [exp_neg,exp_add,exp_log np,exp_log pp,show (p:ℝ)*(n*p:ℝ)⁻¹=1/n by field_simp;ring]
  exact div_le_div_of_nonneg_right (one_le_pow₀ dp) np.le

#print axioms margin_bound
#print axioms union_exp
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
