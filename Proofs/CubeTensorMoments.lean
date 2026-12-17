import EmpiricalSixthWidth
import GaussianLevelResponse
open MeasureTheory Real Set Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.CubeTensorMoments
open Experiments Specification

abbrev Slots (p d:ℕ):= Fin d → Fin p
abbrev Tensor (p d:ℕ):= Slots p d → ℝ
def mark {p:ℕ}(d:ℕ)(x:Vec p):Tensor p d:=fun j=>∏i,x (j i)
def moment {p:ℕ}(P:RowLaw p)(d:ℕ):Tensor p d:=fun j=>∫x,mark d x j ∂(P:Measure (Vec p))
def lin {ι:Type*} [Fintype ι] (k s:ι→ℝ):ℝ:=∑i,k i*s i
def bil {ι:Type*} [Fintype ι] (k:ι→ι→ℝ) (s t:ι→ℝ):ℝ:=∑i,∑j,k i j*s i*t j

theorem mark_int {p d:ℕ} [NeZero p](P:RowLaw p) {M:ℝ} (mom:momentBound P 6 M)
    (d6:d≤6)(j:Slots p d):Integrable (fun x=>mark d x j) (P:Measure (Vec p)):=by
  classical
  have si(c:Fin p):Integrable (fun x:Vec p=>|x c|^6) (P:Measure (Vec p)):=by
    simpa only [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,rpow_natCast] using (mom c).1
  have S:=integrable_finset_sum univ (fun c _=>si c)
  have h:= (integrable_const (μ:=(P:Measure (Vec p))) (1:ℝ)).add S
  have m:Measurable (fun x:Vec p=>mark d x j):=by unfold mark;fun_prop
  apply h.mono' m.aestronglyMeasurable
  filter_upwards with x
  have hp:|mark d x j|≤‖x‖^d:=by
    rw [mark,abs_prod]
    simpa using prod_le_prod (s:=univ) (g:=fun _:Fin d=>‖x‖) (fun _ _=>abs_nonneg _) (fun v _=>norm_le_pi_norm x (j v))
  change |mark d x j|≤1+∑c:Fin p,|x c|^6
  have st:0≤∑c:Fin p,|x c|^6:=by positivity
  obtain ⟨c,hc,hm⟩:=exists_max_image univ (fun c:Fin p=>|x c|) univ_nonempty
  have xn:‖x‖≤|x c|:=(pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr (fun i=>by simpa [Real.norm_eq_abs] using hm i (mem_univ i))
  have a:|x c|^6≤∑i,|x i|^6:=single_le_sum (f:=fun i=>|x i|^6) (fun _ _=>by positivity) hc
  rcases le_total ‖x‖ 1 with sm|lg
  · linarith only [hp,pow_le_one₀ (norm_nonneg x) sm (n:=d),st]
  · have z:‖x‖^d≤‖x‖^6:=pow_le_pow_right₀ lg d6
    have h6:=pow_le_pow_left₀ (norm_nonneg x) xn 6
    linarith only [hp,z,h6,a]

theorem fourth_contract {p:ℕ}[NeZero p](P:RowLaw p) {M:ℝ} (mom:momentBound P 6 M)
    (k:Tensor p 4):
    (∫x,lin k (mark 4 x) ∂(P:Measure (Vec p)))=lin k (moment P 4):=by
  unfold lin moment
  rw [integral_finset_sum _ (fun i _=>(mark_int P mom (by decide:4≤6) i).const_mul _)]
  simp only [integral_const_mul]

theorem cubic_contract {p:ℕ}[NeZero p](P:RowLaw p) {M:ℝ} (mom:momentBound P 6 M)
    (k:Slots p 3→Slots p 3→ℝ):
    let μ:Measure (Vec p):=P
    (∫z:Vec p×Vec p,bil k (mark 3 z.1) (mark 3 z.2) ∂μ.prod μ)=
      bil k (moment P 3) (moment P 3):=by
  intro μ
  have i(c:Slots p 3):Integrable (fun x=>mark 3 x c) μ:=mark_int P mom (by decide) _
  have ij(c b:Slots p 3):Integrable (fun z:Vec p×Vec p=>k c b*mark 3 z.1 c*mark 3 z.2 b) (μ.prod μ):=
    ((i c).const_mul _).mul_prod (i b)
  have F(c b:Slots p 3):(∫z:Vec p×Vec p,k c b*mark 3 z.1 c*mark 3 z.2 b ∂μ.prod μ)=k c b*moment P 3 c*moment P 3 b:=by
    have h:=integral_prod_mul (μ:=μ) (ν:=μ) (f:=fun x=>k c b * mark 3 x c) (g:=fun x=>mark 3 x b)
    simpa only [moment,integral_const_mul] using h
  unfold bil
  rw [integral_finset_sum _ (fun c _=>integrable_finset_sum _ (fun b _=>ij c b))]
  simp_rw [integral_finset_sum _ (fun b _=>ij _ b),F]

end SelfNormalized.CubeTensorMoments
#print axioms SelfNormalized.CubeTensorMoments.cubic_contract
