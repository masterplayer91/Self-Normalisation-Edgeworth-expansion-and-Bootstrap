import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
open Real MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 900000
variable {X:Type*} [MeasurableSpace X] {Q:Measure X} [IsProbabilityMeasure Q]
  {H b R:ℝ} {T W:X→ℝ} {G:Set X}

/-- Each shell costs a constant multiple of the basic scale R.
The measure restricted to the deterministic strip handles even a
nonmeasurable exceptional set, since the threshold event for W is measurable. -/
theorem shell_truncated (rp:0<R) (bn:0≤b)
    (wm:Measurable W) (wi:Integrable W Q) (wn:∀x,0≤W x)
    (small:Q.real {x|x∈G ∧ T x≤R} ≤ H*R)
    (wide:∀r:ℝ,R≤r→(∫x in {x|x∈G ∧ T x≤r},W x ∂Q)≤H*R*r) (k:ℕ):
    Q.real {x|x∈G ∧ T x≤b*W x ∧ T x≤(2:ℝ)^k*R}≤(1+2*k*b)*H*R:=by
  induction k with
  | zero =>
    have s:{x|x∈G ∧ T x≤b*W x ∧ T x≤(2:ℝ)^0*R}⊆{x|x∈G ∧ T x≤R}:=by
      intro x hx
      exact ⟨hx.1,by simpa only [pow_zero,one_mul] using hx.2.2⟩
    simpa only [Nat.cast_zero,mul_zero,zero_mul,add_zero,one_mul] using
      (measureReal_mono s).trans small
  | succ k ih =>
    let r:=(2:ℝ)^k*R
    have h0:0<r:=by unfold r; positivity
    have base:R≤r:=le_mul_of_one_le_left rp.le (one_le_pow₀ (by norm_num))
    have rr:(2:ℝ)^(k+1)*R=2*r:=by unfold r;rw [pow_succ];ring
    let S:={x|x∈G ∧ T x≤2*r}
    let A:={x|r≤b*W x}
    have ma:MeasurableSet A:=measurableSet_le measurable_const (measurable_const.mul wm)
    have mark:=mul_meas_ge_le_integral_of_nonneg (μ:=Q.restrict S)
      (f:=fun x=>b*W x) (ae_of_all _ (fun x=>mul_nonneg bn (wn x)))
      ((wi.const_mul b).integrableOn) r
    rw [integral_const_mul,measureReal_restrict_apply ma] at mark
    have cost:Q.real (A∩S)≤2*b*H*R:=by
      apply le_of_mul_le_mul_left _ h0
      exact mark.trans ((mul_le_mul_of_nonneg_left (wide _ (by linarith:R≤2*r)) bn).trans_eq
        (by ring))
    have sub:{x|x∈G ∧ T x≤b*W x ∧ T x≤(2:ℝ)^(k+1)*R} ⊆
        {x|x∈G ∧ T x≤b*W x ∧ T x≤(2:ℝ)^k*R} ∪ (A∩S):=by
      intro x hx
      rcases le_total (T x) r with tx|tx
      · exact Or.inl ⟨hx.1,hx.2.1,tx⟩
      exact Or.inr ⟨tx.trans hx.2.1,hx.1,hx.2.2.trans_eq rr⟩
    exact (measureReal_mono sub).trans ((measureReal_union_le ..).trans
      ((add_le_add ih cost).trans_eq (by rw [Nat.cast_succ];ring)))

theorem shell_count (n:ℕ) [NeZero n]:
    ∃k:ℕ, 1≤(2:ℝ)^k*(1/(n:ℝ)^2) ∧ (k:ℝ)≤4*log n+1:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  let k:=⌈4*log n⌉₊
  have low:4*log n≤(k:ℝ):=Nat.le_ceil _
  have high:(k:ℝ)≤4*log n+1:=(Nat.ceil_lt_add_one (mul_nonneg
    (by norm_num:0≤(4:ℝ)) (log_natCast_nonneg n))).le
  have lt:(1:ℝ)/2≤log 2:=by
    have v:=one_sub_inv_le_log_of_pos (by norm_num:0<(2:ℝ))
    norm_num at v
    linarith
  refine ⟨k,?_,high⟩
  rw [←mul_div_assoc,mul_one,one_le_div (by positivity),
    ←log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,Nat.cast_ofNat]
  linarith only [low,mul_le_mul_of_nonneg_left lt (Nat.cast_nonneg k)]

#print axioms shell_truncated
#print axioms shell_count

end SelfNormalized.TwoRunBounds.Pop
end
