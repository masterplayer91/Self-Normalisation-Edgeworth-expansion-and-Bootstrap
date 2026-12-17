import SelfNormalized.Section839IntActual
import SelfNormalized.Section839TailCentral
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open EvenFit (outer)
open EvenFit.One (gramResponse)
open OrdinaryWildThreeHalves.AdaptiveSieve
set_option maxHeartbeats 3200000
variable {n p : ℕ} {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ K l g s β f η c τ B a : ℝ}

namespace Strip
open Base
variable {A L r:ℝ} {Y:Vec p→ℝ}
variable [NeZero n] [NeZero p]

theorem large_row (P:ProbabilityMeasure (Vec p)) (n:ℕ) [NeZero n]
    (ym:Measurable Y) (yi:Integrable Y (P:Measure (Vec p))) (yn:∀v,0≤Y v)
    (yb:(∫v,Y v ∂(P:Measure (Vec p)))≤A) (lp:0<L):
    (Base.sample P n).real {x|∃i,L<Y (x i)} ≤ n*A/L := by
  let μ:=Base.sample P n
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos _)
  obtain ⟨yi',av⟩:=iid_average (n:=n) (P:=P) ym yi
  have sn(x:Rows n p):0≤empirical Y x := div_nonneg (sum_nonneg (fun i _=>yn (x i))) np.le
  have sub:{x:Rows n p|∃i,L<Y (x i)}⊆{x|L/n≤empirical Y x}:=by
    rintro x ⟨i,h⟩
    exact div_le_div_of_nonneg_right (h.le.trans (single_le_sum (f:=fun i=>Y (x i))
      (fun i _=>yn _) (mem_univ i))) np.le
  refine (measureReal_mono sub).trans ?_
  have h:=mul_meas_ge_le_integral_of_nonneg (f:=empirical Y) (Filter.Eventually.of_forall sn) yi' (L/n)
  rw [av] at h
  exact ((le_div_iff₀' (div_pos lp np)).mpr (h.trans yb)).trans_eq (by field_simp <;> ring)

theorem score_failure (sc:HasScore (P:Measure (Vec p)) Y L) (rp:0<r) :
    (Base.sample P n).real {x|∃i,r^2*(n:ℝ)^2/(logSize n p)^3 < Y (x i)^2} ≤
      L/r^2 * (logSize n p^3/n) := by
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos _)
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  exact (large_row P n (sc.meas.pow_const 2) sc.second (fun v=>sq_nonneg _) sc.est
    (show 0<r^2*(n:ℝ)^2/(logSize n p)^3 by positivity)).trans_eq (by field_simp <;> ring)

theorem mean_failure (sc:HasScore (P:Measure (Vec p)) Y L) (ln:0≤L)
    (gb:|g|≤B*√(logSize n p)) :
    (Base.sample P n).real {x|1/densityScale p < |g * empirical Y x|} ≤
      9*B^2*L * (logSize n p^3/n) := by
  let D:=logSize n p
  let q:=densityScale p
  have qp:0<q:=by unfold q densityScale; positivity
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos _)
  have dn:1≤D:=logSize_ge_one n p
  have dp:=zero_lt_one.trans_le dn
  have h:=iid_block_fluctuation_sq P (univ:Finset (Fin n)) Y sc.meas sc.second
  simp only [sc.zero,sub_zero,card_univ,Fintype.card_fin] at h
  have mat : Integrable (fun x=>(empirical Y x)^2) (Base.sample P n) := h.1
  have eq : (∫ x,(empirical Y x)^2 ∂Base.sample P n) ≤ L/n :=
    h.2.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sc.est np.le)
      (sq_nonneg _)).trans_eq (by field_simp <;> ring))
  have cost := mul_meas_ge_le_integral_of_nonneg (f:=fun x=>q^2*g^2*(empirical Y x)^2)
    (Filter.Eventually.of_forall fun x=>by positivity) (mat.const_mul (q^2*g^2)) 1
  rw [one_mul,integral_const_mul] at cost
  have sub:{x:Rows n p|1/q < |g * empirical Y x|} ⊆ {x|1≤q^2*g^2*(empirical Y x)^2}:=by
    intro x hx
    have a:=pow_le_pow_left₀ zero_le_one ((div_lt_iff₀' qp).mp hx).le 2
    rw [one_pow,mul_pow,sq_abs,mul_pow] at a
    simpa only [Set.mem_setOf_eq,mul_assoc] using a
  have qb:=pow_le_pow_left₀ qp.le (densityScale_bound (le_refl (logSize n p))) 2
  have gs:=pow_le_pow_left₀ (abs_nonneg g) gb 2
  rw [sq_abs,mul_pow,sq_sqrt dp.le] at gs
  rw [mul_pow,sq_sqrt dp.le] at qb
  refine (measureReal_mono sub).trans (cost.trans ?_)
  refine le_trans (mul_le_mul_of_nonneg_left eq (by positivity : 0≤q^2*g^2)) ?_
  have a:=mul_le_mul qb gs (sq_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_right a (show 0≤L/n by positivity)).trans ?_
  refine le_trans (b:=9*B^2*L*(D^2/n)) (by unfold D;apply le_of_eq;ring) ?_
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ dn (by decide:2≤3)) np.le) (by positivity)

#print axioms mean_failure
end Strip
end OrdinaryWildThreeHalves.Calibration.Endpoints
