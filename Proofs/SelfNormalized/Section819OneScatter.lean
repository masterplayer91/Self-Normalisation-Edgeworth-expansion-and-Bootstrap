import SelfNormalized.Section819OneOrthant
import SelfNormalized.Section818ScatterCombined
import SelfNormalized.Section817CalRank
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open Scatter Section811.Bridge
variable {D Q L t:ℝ}

theorem off_failure (d w:Vec n) (tp:0<t) (out:w∉failure d t) :
    Scatter.U d w/√(1+V d w)<t ↔ 2*Scatter.U d w/(1+(1+V d w)) < t:=by
  have q:=square_nn d w
  have qp:0<1+(1+V d w):=by linarith only [q]
  have h:2*√(1+V d w)≤1+(1+V d w):=by
    nlinarith only [sq_nonneg (√(1+V d w)-1),sq_sqrt q]
  have a:=mul_le_mul_of_nonneg_left h tp.le
  rcases q.eq_or_lt with z|pos
  · simp [square_zero d w z.symm,tp]
  rw [div_lt_iff₀ (sqrt_pos.mpr pos),div_lt_iff₀ qp]
  constructor
  · intro l;linarith only [l,a]
  · intro u
    by_contra! l
    exact out ⟨l,by linarith only [u],q⟩

def tangentCDF (ν:ProbabilityMeasure ℝ) (c:ℝ) (x:Rows n p) (t:ℝ):=
  (sample ν n).real {w:Vec n|∀j∈keepColumns c x, 2*((∑i,resample x w i j)/√n)/(1+coordinateEmpiricalSquare j (resample x w)) < t}

theorem screened_event [NeZero p] (x:Rows n p) (w:Vec n) (tn:0<t):
    OrdinaryWildThreeHalves.score (resample (screen c x) w)<t ↔
    ∀j∈keepColumns c x,column (resample x w) j<t:=by
  simp only [OrdinaryWildThreeHalves.score, Finset.sup'_lt_iff,Finset.mem_univ,forall_true_left]
  change (∀j,column (resample (screen c x) w) j<t)↔_
  constructor
  · intro h j hj
    have lostj:j∉lost c x:=by rw [mem_lost];exact (mem_keep ..).mp hj
    simpa only [column,resample,screen,if_neg lostj] using h j
  · intro h j
    by_cases lostj:j∈lost c x
    · simpa [column,resample,screen,lostj] using tn
    · have hj:j∈keepColumns c x:=by rw [mem_keep,←mem_lost];exact lostj
      simpa only [column,resample,screen,if_neg lostj] using h j hj

theorem compare_screen [NeZero n] [NeZero p] (ν:ProbabilityMeasure ℝ) (c:ℝ) (x:Rows n p)
    {t:ℝ} (tn:0<t):
    |leftFit ν (screen c x) t-tangentCDF ν c x t| ≤
    ∑j∈keepColumns c x, ((sample ν n).real (failure (coeff x j) t)+
        (sample ν n).real (failure (-(coeff x j)) t)):=by
  let μ:=sample ν n
  let J:=keepColumns c x
  let E:=fun j=>failure (coeff x j) t ∪ failure (-(coeff x j)) t
  let F:=⋃j∈J,E j
  let A:={w:Vec n|OrdinaryWildThreeHalves.score (resample (screen c x) w)<t}
  let T:={w:Vec n|∀j∈J,2*((∑i,resample x w i j)/√n)/(1+coordinateEmpiricalSquare j (resample x w)) < t}
  have eq(w:Vec n) (out:w∉F): w∈A ↔ w∈T:=by
    change OrdinaryWildThreeHalves.score (resample (screen c x) w)<t ↔ ∀j∈J,_
    rw [screened_event x w tn]
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    have away:w∉E j:=fun h=>out (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,h⟩⟩)
    rw [column_id,off_failure (coeff x j) w tn (fun h=>away (Or.inl h)),sum_id,scatter_id]
  have sub:A⊆T∪F:=by
    intro w hw
    by_cases h:w∈F
    · exact Or.inr h
    · exact Or.inl ((eq w h).mp hw)
  have rev:T⊆A∪F:=by
    intro w hw
    by_cases h:w∈F
    · exact Or.inr h
    · exact Or.inl ((eq w h).mpr hw)
  have h:μ.real A≤μ.real T+μ.real F:=(measureReal_mono sub).trans (measureReal_union_le ..)
  have r:μ.real T≤μ.real A+μ.real F:=(measureReal_mono rev).trans (measureReal_union_le ..)
  change |μ.real A-μ.real T|≤_
  have q:|μ.real A-μ.real T|≤μ.real F:=abs_le.mpr ⟨by linarith only [r],by linarith only [h]⟩
  exact q.trans ((measureReal_biUnion_finset_le J E).trans
    (sum_le_sum (fun _ _=>measureReal_union_le ..)))

theorem nonlinear_bound [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    {F:Matrix (Fin p) (Fin p) ℝ} {K s a N:ℝ}
    (data:dataClass P M κ K)
    (fac:∀i j,(∑ b,F i b*F j b)=WildCountSupport.Specification.correl P i j)
    (wt:weightClass ν B) (gap:ScalarGap ν a) (ap:0<a)
    (bn:0≤B) (cp:0<c) (cu:c≤1) (qp:0<Q) (ln:0≤L) (nn:0≤N)
    {x:Rows n p} (g:GoodMid P c Q x) (ru:rate n p≤1) (sn:0≤s) (tn:0<t)
    (near:|min s t-s| *(1+|s|)≤1) (tu:t≤L*√(logSize n p)) :
    N * |leftFit ν (screen c x) t-tangentCDF ν c x t| ≤
    allWidth n P F s ((1+scalarPrice Q L)*(N*(2*pen (colBound Q c) B L a))) 1 x :=by
  let S:=keepColumns c x
  let H:=2*pen (colBound Q c) B L a
  let z:=(1+scalarPrice Q L)*(N*H)
  have hn:0≤H:=mul_nonneg (by norm_num) (pen_nonneg _ _ _ ap)
  have snn:=scalarPrice_nn Q L
  have zn:0≤z:=by unfold z; positivity
  have step:=bill_sum data fac x S (fun j h=>g.2.2 j ((mem_keep c x j).mp h)) ru sn tn.le near tu zn
  let W:=allWidth n P F s z 1 x
  have wn:0≤W:=sum_nonneg (fun _ _=>mul_nonneg (weight_nn zn _ _ _) (width_nn ..))
  have cmp: |leftFit ν (screen c x) t-tangentCDF ν c x t| ≤
      H*(∑j∈S,exp (-t^2/2)*(1+t)*bill (logSize n p) (coeff x j)):=by
    refine (compare_screen ν c x tn).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun j hj=>both_signs wt gap ap (coeff x j) (colBound_pos qp cp).le
      (logSize_ge_one n p) ln bn tn.le tu
      (retained_design data g cp cu qp ru j ((mem_keep c x j).mp hj))
  apply le_of_mul_le_mul_left _ (by positivity:0<1+scalarPrice Q L)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cmp nn)
    (by positivity:0≤1+scalarPrice Q L)).trans ?_
  rw [←mul_assoc N,←mul_assoc]
  exact step.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) wn)


end OrdinaryWildThreeHalves.EvenFit.One
