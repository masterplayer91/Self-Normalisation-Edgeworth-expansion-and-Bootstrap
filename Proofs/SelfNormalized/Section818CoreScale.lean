import SelfNormalized.Section818CoreDef
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2000000

variable {n p:ℕ} {M κ K c:ℝ} {P:ProbabilityMeasure (Vec p)}

def midPrice (M:ℝ) := uniformOrderConstant*(1+M)
def midBar (M:ℝ) := 6+2*midPrice M

theorem midDeviation [NeZero n] {D T:ℝ} (dp:0<D)
    (P:ProbabilityMeasure (Vec p)) (f:Vec p→ℝ) (fm:Measurable f)
    (cap:∀x,|f x|≤2*n/D) (avg:|∫x,f x ∂(P:Measure (Vec p))|≤T)
    (var:(∫x,(f x)^2 ∂(P:Measure (Vec p)))≤(2*n/D)*T):
    (sample P n).real {x|6+2*T≤|blockAverage univ f x|}≤2*exp (-3*D):=by
  let s:=D/(2*n)
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos _)
  have sp:0<s:=by unfold s;positivity
  have sc:s*(2*n/D)≤1:=by unfold s;field_simp
  apply (variance_sensitive_average P f fm cap sp sc avg var).trans
  apply le_of_eq
  congr 2
  unfold s
  field_simp
  ring

theorem midScale [NeZero n] [NeZero p] (cp:0<c) (cu:c≤1) (ru:rate n p≤1):
    let D:=logSize n p
    let m:ℝ:=truncOrder (rate n p)
    let lo:=c*√n/(m*D)
    let mid:=c*√n/(m*√D)
    let a:=m*D
    let r:=m^2*(√D)^3/√n
    let U:=uniformOrderConstant
    1≤m ∧ 0<lo ∧ lo≤mid ∧ 0<r ∧ r≤U ∧ a/lo^2≤U/c^2 ∧
      a^2≤n/D*U ∧ a*lo^2≤n/D ∧ r*lo^3≤n/D ∧ mid/√n/a≤1/(m^2*(√D)^3) := by
  intro D m lo mid a r U
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sn:=sqrt_pos.mpr np
  have d1:1≤D:=logSize_ge_one ..
  have dp:=zero_lt_one.trans_le d1
  have sp:=sqrt_pos.mpr dp
  have ds:√D≤D:=by nlinarith [sq_sqrt dp.le]
  have m1:1≤m:=(retained_scale_arithmetic (n:=n) (p:=p) cp cu ru).1
  have mp:=zero_lt_one.trans_le m1
  have rp:0<rate n p:=by rw [rate_sqrt_form];positivity
  have m4:m^4*rate n p≤U:=by
    apply Real.le_sqrt_of_sq_le;convert truncation_budget rp ru using 1;ring
  have a2:m^2*rate n p≤U:=(mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ m1 (by decide)) rp.le).trans m4
  have a3:m^3*(rate n p)^2≤U:=(mul_le_mul
    (pow_le_pow_right₀ m1 (by decide:3≤4))
    (show (rate n p)^2≤rate n p by simpa only [pow_two] using mul_le_of_le_one_right rp.le ru)
    (sq_nonneg _) (by positivity)).trans m4
  have a4:m^2*(rate n p)^2≤U:=(mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ m1 (by decide:2≤3)) (sq_nonneg _)).trans a3
  have e:rate n p=D*√D/√n:=rate_sqrt_form
  have e2:(rate n p)^2=D^3/(n:ℝ):=rate_squared
  have e3:(√D)^3=D*√D:=by rw [pow_succ,sq_sqrt dp.le]
  have cc:=cu.trans m1
  refine ⟨m1,by unfold lo;positivity,?_,by unfold r;positivity,?_,?_,?_,?_,?_,?_⟩
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left ds mp.le)
  · unfold r;rw [e3, mul_div_assoc, ←e];exact a2
  · have id:a/lo^2=m^3*rate n p^2/c^2:=by
      unfold a lo;rw [div_pow,mul_pow,sq_sqrt np.le,e2];field_simp;ring
    rw [id]; exact div_le_div_of_nonneg_right a3 (sq_nonneg _)
  · have eq:a^2=n/D*(m^2*(rate n p)^2):=by unfold a;rw [e2];field_simp;ring
    rw [eq];exact mul_le_mul_of_nonneg_left a4 (by positivity)
  · have eq:a*lo^2=n/D*(c^2/m):=by
      unfold a lo;rw [div_pow,mul_pow,sq_sqrt np.le];field_simp;ring
    rw [eq];exact mul_le_of_le_one_right (by positivity) ((div_le_one mp).mpr
      ((pow_le_one₀ cp.le cu).trans m1))
  · have eq:r*lo^3=n/D*(c^3/m)*(√D/D):=by
      unfold r lo;rw [e3];field_simp
      ring_nf
      rw [show (√(n:ℝ))^3=(√(n:ℝ))^2*√n by ring,sq_sqrt np.le]
      <;>ring
    rw [eq]
    refine (mul_le_of_le_one_right (by positivity) ((div_le_one dp).mpr ds)).trans ?_
    exact mul_le_of_le_one_right (by positivity) ((div_le_one mp).mpr
      ((pow_le_one₀ cp.le cu).trans m1))
  · have eq:mid/√n/a=c/(m^2*(√D)^3):=by
      unfold mid a;rw [e3];field_simp;ring
    rw [eq];exact div_le_div_of_nonneg_right cu (by positivity)

end OrdinaryWildThreeHalves.EvenFit
