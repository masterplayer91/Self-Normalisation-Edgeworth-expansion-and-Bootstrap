import SelfNormalized.Section820BandShift
import SelfNormalized.Section811Strip
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip EvenFit
set_option maxHeartbeats 1800000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U:ℝ}

def bandQ (n p:ℕ):=√(logSize n p)/√(n:ℝ)
def bandTop (n p:ℕ) (b:ℝ):= b*√n/√(logSize n p)
def bandMid (n p:ℕ) (b:ℝ):= b*√n/((truncOrder (rate n p):ℝ)*√(logSize n p))
def bandD (n p:ℕ) (M b:ℝ):= M/(bandMid n p b)^3+4*bandQ n p
def bandH (n p:ℕ) (M b:ℝ):=bandD n p M b+bandTop n p b/n
def bandX (M b:ℝ):=centerBandConstant M 0 b 0
def bandE (n p:ℕ) (M b:ℝ): Set (Rows n p):=
  {x|∃j:Fin p, bandD n p M b ≤ |blockAverage univ (fun y:Vec p=>cut (bandMid n p b) (y j)) x| ∨
    (j∈keepColumns b x ∧ bandH n p M b ≤|(∑i,x i j)/(n:ℝ)|)}
def multE (n p:ℕ) (B:ℝ):Set (Vec n):=
  {w|¬(∀i, |w i|≤B) ∨ 8*(B+1)*bandQ n p ≤ |(∑i,w i)/(n:ℝ)|}

theorem q_le_rate [NeZero n] [NeZero p]:bandQ n p≤rate n p:=by
  rw [rate_sqrt_form,bandQ]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (sqrt_nonneg _) (logSize_ge_one ..)) (by positivity)

theorem bandE_cost [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) {b:ℝ} (bp:0<b) (bu:b≤1) (ru:rate n p≤1):
    (sample P n).real (bandE n p M b)≤2*(rate n p)^2:=by
  let u:=bandMid n p b
  let v:=bandTop n p b
  let l:=b*√n/((truncOrder (rate n p):ℝ)*logSize n p)
  let h:=1/((truncOrder (rate n p):ℝ)*logSize n p)
  let m:ℝ:=truncOrder (rate n p)
  have m1:1≤m:=(retained_scale_arithmetic (n:=n) (p:=p) bp bu ru).1
  have mp:0<m:=by linarith
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dp:0<logSize n p:=zero_lt_one.trans_le (logSize_ge_one ..)
  have up:0<u:=by change 0<b*√n/(m*√(logSize n p));positivity
  have vp:0≤v:=by unfold v bandTop;positivity
  have qu:bandQ n p*u≤1:=by
    rw [show bandQ n p*u=b/m by dsimp [u,bandMid,bandQ,m];field_simp;ring]
    exact (div_le_one mp).mpr (bu.trans m1)
  let j₀:Fin p:=0
  have w:=simultaneous_retained_centers (n:=n) P (lo:=l) (h:=h) data vp
    (show |(0:ℝ)| *v≤0 by simp) up vp j₀ qu
  dsimp only at w
  have law:((sample P n).tilted (fun x=>∑i,(0:ℝ)*cut v (x i j₀)))=sample P n:=by
    simp only [zero_mul,sum_const_zero];exact tilted_zero _
  rw [law] at w
  simp only [mul_zero,exp_zero,abs_zero,zero_mul,zero_add,show (1:ℝ)+3=4 by norm_num] at w
  have sub:bandE n p M b⊆{x:Rows n p|∃j:Fin p,bandD n p M b≤|blockAverage univ (fun y:Vec p=>cut u (y j)) x|∨
       (¬omitted (fun i=>x i j) l u v h ∧ bandH n p M b≤|(∑i,x i j)/(n:ℝ)|)}:=by
    rintro x ⟨j,hj⟩
    exact ⟨j,hj.imp id (fun r=>⟨(mem_keep ..).mp r.1,r.2⟩)⟩
  exact (measureReal_mono sub).trans (w.trans ((mul_assoc ..).le.trans
    (mul_le_mul_of_nonneg_left (per_column_exception_budget ..) (by norm_num))))

theorem multE_cost [NeZero n] [NeZero p] (wt:weightClass ν B) (bn:0≤B) (ru:rate n p≤1/2):
    (sample ν n).real (multE n p B)≤2*(rate n p)^2:=by
  let F:=fun y:ℝ=>cut (B+1) y
  have bp:0<B+1:=by positivity
  have mf:Measurable F:=cut_measurable _
  have fb:∀y,|F y|≤B+1:=abs_cut_cap bp.le
  have eq: (∫y,F y ∂(ν:Measure ℝ))=0:=(integral_congr_ae
    (wt.2.2.mono fun y hy=>show F y=y by simp [F,cut,hy.trans (le_add_of_nonneg_right zero_le_one)])).trans wt.1
  let d:=8*(B+1)*bandQ n p
  have hp:=zero_lt_one.trans_le (logSize_ge_one n p)
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dp:0<d:=by unfold d bandQ;positivity
  have db:d≤4*(B+1):=by
    unfold d
    exact (mul_le_mul_of_nonneg_left (q_le_rate.trans ru) (by positivity)).trans_eq (by ring)
  have tail:=bounded_iid_average_tail (n:=n) ν F mf bp fb dp db
  simp only [eq,sub_zero] at tail
  have cap:∀ᵐw ∂sample ν n,∀i, |w i|≤B:=ae_all_iff.mpr fun i=>Section811.coord_ae wt.2.2 i
  have sub:multE n p B≤ᵐ[sample ν n] {w|d≤|blockAverage univ F w|}:=by
    filter_upwards [cap] with w hw
    intro h
    have id:(blockAverage univ F w)=(∑i,w i)/n:=by
      unfold blockAverage
      rw [sum_congr rfl (fun i _=>show F (w i)=w i by
         simp [F,cut,(hw i).trans (le_add_of_nonneg_right zero_le_one)])]
    change d≤|blockAverage univ F w|
    rw [id];exact h.resolve_left (not_not.mpr hw)
  have dy:-(n:ℝ)*d^2/(16*(B+1)^2)= -4*logSize n p:=by
    unfold d bandQ
    rw [mul_pow,div_pow,sq_sqrt hp.le,sq_sqrt np.le]
    field_simp;ring
  rw [dy] at tail
  have tol:exp (-4*logSize n p)≤rate n p^2:=
    (exp_le_exp.mpr (by linarith only [hp]: -4*logSize n p≤ -3*logSize n p)).trans
      ((le_mul_of_one_le_left (exp_nonneg _) (by exact_mod_cast NeZero.pos p)).trans
        (per_column_exception_budget ..))
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)).trans (tail.trans (mul_le_mul_of_nonneg_left tol (by norm_num)))

end OrdinaryWildThreeHalves.EvenFit.One
