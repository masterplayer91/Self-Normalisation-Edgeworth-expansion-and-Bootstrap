import RareCrossing
import MarkedGaussianNoise
namespace SelfNormalized.MovingGaussianColumn
open MeasureTheory ProbabilityTheory Real Set Filter GrowingMarkResponse DeletedGaussianTail PositiveScalar Student
open scoped Topology
noncomputable section
theorem shifted_tail (m:ℕ→ℕ) (x:ℕ→ℝ) (c:ℝ) (hx:Tendsto x atTop atTop)
    (hm:Tendsto m atTop atTop) (big:Tendsto (fun n=>(m n:ℝ)/(x n)^4) atTop atTop) :
    Tendsto (fun n=>(iidNormal (m n)).real {g| c<x n*(selfRoot g-x n)}/Q (x n)) atTop (𝓝 (exp (-c))) := by
  let t:=fun n=>x n+c/x n
  have invx:=tendsto_inv_atTop_zero.comp hx
  have scaled:Tendsto (fun n=>x n*(t n-x n)) atTop (𝓝 c):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [hx.eventually_gt_atTop 0] with n p
    dsimp [t];field_simp
  have rel:Tendsto (fun n=>t n/x n) atTop (𝓝 1):=by
    have h:=((invx.pow 2).const_mul c).const_add 1
    simp only [zero_pow (by decide:2≠0),mul_zero,add_zero] at h
    apply h.congr'
    filter_upwards [hx.eventually_gt_atTop 0] with n p
    dsimp [t];field_simp;ring
  have b0:Tendsto (fun n=>(x n)^4/(m n:ℝ)) atTop (𝓝 0):=by exact big.inv_tendsto_atTop.congr (fun n=>by simp [inv_div])
  have mc:Tendsto (fun n=>(m n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hm
  have st:Tendsto (fun n=>(1+(t n)^4)/(m n:ℝ)) atTop (𝓝 0):=by
    have h:=mc.inv_tendsto_atTop.add ((rel.pow 4).mul b0)
    simp only [one_pow,one_mul,add_zero] at h
    apply h.congr'
    filter_upwards [hx.eventually_gt_atTop 0,mc.eventually_gt_atTop 0] with n xp mp
    field_simp [xp.ne',mp.ne']
  have h:=(raw_tail_ratio m t hm st).mul (shifted_mills x t hx scaled)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [hx.eventually_gt_atTop 0] with n xp
  change (1-rawCdf _ _)/Q (t n)*(Q (t n)/Q (x n))=_
  rw [div_mul_div_cancel₀ (CriticalProducts.gaussian_survival_pos _).ne']
  congr 1
  have eq:{g:Fin (m n)→ℝ|c<x n*(selfRoot g-x n)}={g|selfRoot g≤t n}ᶜ:=by
    ext g
    simp only [Set.mem_setOf_eq,Set.mem_compl_iff,not_le,t]
    rw [mul_comm (x n),←div_lt_iff₀ xp];constructor <;> intro hh <;> linarith
  have ms:Measurable (@selfRoot (m n)):=by unfold selfRoot total sumsq;fun_prop
  rw [eq,measureReal_compl (measurableSet_le ms measurable_const),measureReal_univ_eq_one]
  rfl
end
end SelfNormalized.MovingGaussianColumn
#print axioms SelfNormalized.MovingGaussianColumn.shifted_tail
