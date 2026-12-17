import SelfNormalized.Section820OneAmplify
import SelfNormalized.Section818LargeLevel
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

namespace Drop

def budget:ℝ:=40^8*exp 1

def allowance (c:ℝ):=√(1+3*budget/c^2)
def stretch (c B:ℝ):=4*(B+1)*(allowance c+1)

theorem scale_bound {m D N r:ℝ} (mp:1≤m) (dp:1≤D) (np:0<N)
    (eq:r^2=D^3/N) (cap:m^8*r^2≤budget) (_cp:0<c):
    c^2 ≤ (c*√N/(m*D))^2 * budget:=by
  have f:=mul_le_mul (pow_le_pow_right₀ mp (by decide:2≤8))
    (pow_le_pow_right₀ dp (by decide:2≤3)) (sq_nonneg _) (by positivity)
  have q:m^2*D^2 ≤ budget*N:=by
    rw [eq,←mul_div_assoc,div_le_iff₀ np] at cap
    exact f.trans cap
  rw [div_pow,mul_pow,sq_sqrt np.le,mul_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left q (sq_nonneg c)).trans_eq (by ring)

theorem masks [NeZero n] [NeZero p] {b₀ b a:ℝ} (ap:0<a) (ab:a≤b) (ao:a≤b₀)
    (bu:b≤1/2) (ou:b₀≤1/2) (bn:0≤B) (ru:rate n p≤1)
    (x:Rows n p) (w:Vec n) (bw:∀i,|w i|≤B):
    keepColumns a (amplify (stretch a B) x) ⊆
      keepColumns b₀ x ∩ keepColumns b (resample x w):=by
  let D:=logSize n p
  let r:=rate n p
  let m:ℝ:=truncOrder r
  let K:=stretch a B
  let A:=allowance a
  have dp:1≤D:=logSize_ge_one n p
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have d0:0<D:=by linarith
  have sd:1≤√D:=by simpa using sqrt_le_sqrt dp
  have rp:0<r:=by unfold r;rw [rate_sqrt_form];change 0<D*√D/√(n:ℝ);positivity
  have mp:1≤m:=by unfold m;exact_mod_cast (order_drop rp ru).1
  have m0:0<m:=by linarith
  have kp:0<K:=by unfold K stretch allowance;positivity
  let lo:=(fun c:ℝ=>c*√n/(m*D))
  let mid:=(fun c:ℝ=>c*√n/(m*√D))
  let top:=(fun c:ℝ=>c*√n/√D)
  let h:=1/(m*D)
  have low:0≤lo a:=by unfold lo;positivity
  have hu:h≤1:= (div_le_one (by positivity)).mpr (one_le_mul_of_one_le_of_one_le mp dp)
  have cap:top a ^2/(n:ℝ)≤1:=by
    unfold top
    rw [div_pow,mul_pow,sq_sqrt np.le,sq_sqrt d0.le,div_right_comm,mul_div_cancel_right₀ _ np.ne']
    exact (div_le_one d0).mpr (by nlinarith)
  have lowB:a^2≤lo a^2*budget:=scale_bound mp dp np (rate_squared (n:=n) (p:=p))
    (truncation_budget rp ru) ap
  have A0:0≤A:=sqrt_nonneg _
  have K4:4≤K:=by unfold K stretch;change 4≤4*(B+1)*(A+1);nlinarith
  have retain (j:Fin p) (ok:¬omitted (fun i=>K*x i j) (lo a) (mid a) (top a) h)
      {y:Rows n p} {c:ℝ} (ac:a≤c) (cu:c≤1/2)
      (bound:∀i,lo c< |y i j|→2*|y i j|≤|K*x i j|):j∈keepColumns c y:=by
    have cn:=ap.trans_le ac
    have lt:lo a≤lo c:=by unfold lo;gcongr
    have mt:mid a≤mid c:=by unfold mid;gcongr
    have ht:top a≤top c:=by unfold top;gcongr
    have lm:lo c≤mid c:=by
      unfold lo mid
      have sd':√D≤D:=Real.sqrt_le_iff.mpr ⟨d0.le,by nlinarith⟩
      gcongr
    have lh:lo c≤top c:=by
      apply lm.trans;unfold mid top
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_left (by positivity) mp)
    have tc:mid c^2/(n:ℝ)≤h/4:=by
      unfold mid h
      rw [div_pow,mul_pow,mul_pow,sq_sqrt np.le,sq_sqrt d0.le,div_right_comm,
        mul_div_cancel_right₀ _ np.ne',div_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have s:4*c^2≤m:=by nlinarith
      linarith only [mul_le_mul_of_nonneg_right s (show 0≤m*D by positivity)]
    exact (mem_keep c y j).mpr
      (retained_shift ok (by unfold h;positivity) low lt mt ht lm lh tc bound)
  intro j hj
  have ok:¬omitted (fun i=>K*x i j) (lo a) (mid a) (top a) h:=(mem_keep ..).mp hj
  have mean:=retained_mean ok hu cap
  rw [←mul_sum,mul_div_assoc] at mean
  have ma:|K*((∑i,x i j)/(n:ℝ))|≤A*lo a:=by
    refine (sq_le_sq₀ (abs_nonneg _) (mul_nonneg A0 low)).mp (mean.trans ?_)
    have b:0≤budget:=by unfold budget;positivity
    unfold A allowance
    rw [mul_pow,sq_sqrt (by positivity),add_mul,one_mul,div_mul_eq_mul_div]
    apply add_le_add le_rfl
    rw [le_div_iff₀ (by positivity)];linarith only [lowB]
  apply Finset.mem_inter.mpr
  constructor
  · refine retain j ok ao ou ?_
    intro i _
    rw [abs_mul,abs_of_pos kp]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · refine retain j ok ab bu ?_
    intro i e
    have val:=mul_le_mul_of_nonneg_left (abs_sub (x i j) ((∑i,x i j)/n)) kp.le
    rw [mul_add] at val
    conv_rhs at val => rw [←abs_of_pos kp,←abs_mul,←abs_mul]
    have q:K*|resample x w i j| ≤ B*(|K*x i j|+A*lo a):=by
      rw [resample,abs_mul,mul_left_comm]
      exact mul_le_mul (bw i) (val.trans (add_le_add le_rfl ma)) (by positivity) bn
    have la:lo a≤lo b:=by unfold lo;gcongr
    have d:B*A*lo a ≤ B*A*|resample x w i j|:=
      mul_le_mul_of_nonneg_left (la.trans e.le) (by positivity)
    have id:K=4*(B+1)*(A+1):=rfl
    apply le_of_mul_le_mul_left _ (by positivity:0<B+1)
    conv_lhs at q => rw [id]
    linarith only [q,d,abs_nonneg (K*x i j),abs_nonneg (resample x w i j),
      mul_nonneg bn (abs_nonneg (resample x w i j)),mul_nonneg A0 (abs_nonneg (resample x w i j)),
      mul_nonneg (mul_nonneg bn A0) (abs_nonneg (resample x w i j))]
end Drop

end OrdinaryWildThreeHalves.EvenFit.One
