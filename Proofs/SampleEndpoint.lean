import SampleEvents
import LocalizedRectangles
open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.CoarseSample
open Specification Experiments GrowingGaussian

def endpointDecay (M:ℝ):ℝ:=min (1/128) ((antiScale M)^2/4)
def sampleHeight (M:ℝ) (p:ℕ) (D:ℝ):ℝ:=sqrt ((ell p+D)/endpointDecay M)

theorem endpointDecay_pos {M:ℝ} (mM:0≤M):0<endpointDecay M:=by unfold endpointDecay antiScale;positivity

/-- Uniform exponential tails for each self-normalized marginal without symmetry,
a moment generating function, or a positive denominator convention. -/
theorem coordinate_tail {p n:ℕ} (hn:0<n) (P:RowLaw p) (j:Fin p) {q M:ℝ}
    (mq:3≤q) (mM:0≤M) (mom:momentBound P q M) (std:standardRows P) {h:ℝ} (hh:0<h) :
    (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real {x:Rows n p|h<abs (component x j)} ≤ 4*exp (-endpointDecay M*h^2) :=by
  classical
  let μ:Measure (Vec p):=P
  let ν:=Measure.pi (fun _:Fin n=>μ)
  let β:=h/(16*sqrt n)
  let a:=antiScale M
  let c:=endpointDecay M
  let R:=exp (-c*h^2)
  by_cases hnlarge:sqrt n≤h
  · have empty:{x:Rows n p|h<abs (component x j)}=∅:=by
      apply eq_empty_iff_forall_not_mem.mpr;intro x;exact not_lt.mpr ((abs_root_le (fun i=>x i j)).trans hnlarge)
    rw [empty];simp;positivity
  have hv:h^2≤n:=by nlinarith [mul_self_le_mul_self hh.le (le_of_not_ge hnlarge),sq_sqrt (show 0≤(n:ℝ) by positivity)]
  have an:0<a:=by dsimp [a,antiScale];positivity
  have bb:(n:ℝ)*β^2=h^2/256:=by dsimp [β];rw [div_pow,mul_pow,sq_sqrt (by positivity)];field_simp;ring
  have csmall:c≤1/128:=min_le_left ..;have ca:c≤a^2/4:=min_le_right ..
  let Θ (f:Vec p→ℝ) (t:ℝ):Set (Rows n p):={x | t≤∑i,f (x i)}
  have posneg (u:ℝ) (us:u^2=β^2): ν.real (Θ (fun z=>cut (u*z j)) (h^2/64))≤R:=by
    apply (iid_chernoff μ n _ (cut_meas.comp (measurable_const.mul (measurable_pi_apply j))) (fun z=>cut_le_one _) (sample_laplace P j mq mM mom std u).1 _).trans
    apply exp_le_exp.mpr;rw [us];nlinarith [mul_le_mul_of_nonneg_right csmall (sq_nonneg h)]
  have nbad:ν.real (Θ (fun z=>bad (β*z j)) (h^2/4))≤R:=by
    apply (iid_chernoff μ n _ (bad_meas.comp (measurable_const.mul (measurable_pi_apply j))) (fun z=>bad_le_one _) (sample_laplace P j mq mM mom std β).2.1 _).trans
    apply exp_le_exp.mpr;nlinarith [mul_le_mul_of_nonneg_right csmall (sq_nonneg h),sq_nonneg h]
  have denom:ν.real (Θ (fun z=> -(a*z j)^2) (-a^2*n/4))≤R:=by
    apply (iid_chernoff μ n _ (by fun_prop) (U:=0) (fun z=>neg_nonpos.mpr (sq_nonneg _)) (sample_laplace P j mq mM mom std β).2.2 _).trans
    apply exp_le_exp.mpr;nlinarith only [mul_le_mul_of_nonneg_right ca (sq_nonneg h),mul_le_mul_of_nonneg_left hv (sq_nonneg a)]
  let F:Fin 4→Set (Rows n p):=![Θ (fun z=>cut (β*z j)) (h^2/64),Θ (fun z=>cut (-β*z j)) (h^2/64),Θ (fun z=>bad (β*z j)) (h^2/4),Θ (fun z=> -(a*z j)^2) (-a^2*n/4)]
  have big:{x:Rows n p|h<abs (component x j)} ⊆ ⋃i,F i:=by
    intro x hx;rcases four_events hn (fun i=>x i j) hh an hx with h|h|h|h
    · exact mem_iUnion.mpr ⟨0,h⟩
    · exact mem_iUnion.mpr ⟨1,h⟩
    · exact mem_iUnion.mpr ⟨2,h⟩
    · exact mem_iUnion.mpr ⟨3,h⟩
  have rates(i:Fin 4):ν.real (F i)≤R:=by
    fin_cases i
    · exact posneg β rfl
    · exact posneg (-β) (by ring)
    · exact nbad
    · exact denom
  have sub:=(measureReal_mono (μ:=ν) big).trans (measureReal_iUnion_fintype_le F)
  simpa [R,c] using sub.trans (Finset.sum_le_sum (fun i _=>rates i))

theorem sample_rectangle_crop {p n:ℕ} (hn:0<n) (P:RowLaw p) {q M:ℝ}
    (mq:3≤q) (mM:0≤M) (mom:momentBound P q M) (std:standardRows P) {h:ℝ} (hh:0<h) (B:Set (Vec p)) :
    rectangleMass P n (B\(B∩cube h))≤4*p*exp (-endpointDecay M*h^2) :=by
  let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
  let E (i:Fin p):Set (Rows n p):={x|h<abs (component x i)}
  have sub:{x:Rows n p|(fun j=>component x j)∈B\(B∩cube h)} ⊆ ⋃i,E i :=by
    rintro x ⟨hx,nh⟩;have u:¬∀i,|component x i|≤h:=fun hc=>nh ⟨hx,hc⟩
    push_neg at u;simpa [E] using u
  have z:=(measureReal_mono (μ:=μ) sub).trans ((measureReal_iUnion_fintype_le E).trans (Finset.sum_le_sum (fun i _=>coordinate_tail hn P i mq mM mom std hh)))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  exact z.trans_eq (by ring)

end SelfNormalized.CoarseSample
