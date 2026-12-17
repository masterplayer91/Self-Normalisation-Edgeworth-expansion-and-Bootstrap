import SampleEndpoint
open MeasureTheory Set Real
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.FixedDimension
open Specification Experiments Deletion EndpointVariance CoarseSample

def rowMarks {p} (τ:ℝ):Set (Vec p):={x|∃j,τ<abs (x j)}
def coordinateClip {p} (τ:ℝ) (x:Vec p):Vec p:=fun j=>truncate τ (x j)
def trueEvent {p n} (S:Set (Vec p)) : Set (Rows n p):={x|(fun j=>component x j)∈S}
def cutEvent {p n} (τ:ℝ) (S:Set (Vec p)):Set (Rows n p):={x|(fun j=>component (fun i=>coordinateClip τ (x i)) j)∈S}

private theorem mark_meas {p} (τ:ℝ):MeasurableSet (rowMarks (p:=p) τ):=by
  have e:rowMarks (p:=p) τ=⋃j:Fin p,{x:Vec p|τ<abs (x j)}:=by ext x;simp [rowMarks]
  rw [e];exact MeasurableSet.iUnion (fun j=>measurableSet_lt measurable_const (measurable_pi_apply j).abs)

theorem mark_bound {p} (P:RowLaw p) {q M τ:ℝ} (q0:0<q) (tp:0<τ) (mom:momentBound P q M) :
    (P:Measure (Vec p)).real (rowMarks τ)≤p*(M/τ^q):=by
  let S(j:Fin p):Set (Vec p):={x|τ<abs (x j)}
  have sub:rowMarks τ=⋃j,S j:=by ext x;simp [rowMarks,S]
  have cost(j:Fin p):(P:Measure (Vec p)).real (S j)≤M/τ^q:=by
    have b:=mul_meas_ge_le_integral_of_nonneg (f:=fun x:Vec p=>|x j|^q) (ae_of_all _ fun x=>rpow_nonneg (abs_nonneg _) q) (mom j).1 (τ^q)
    have mon: S j⊆{x:Vec p|τ^q≤|x j|^q}:=fun x hx=>(rpow_lt_rpow tp.le hx q0).le
    apply (measureReal_mono (μ:=(P:Measure _)) mon).trans
    apply (le_div_iff₀ (rpow_pos_of_pos tp _)).mpr;rw [mul_comm];exact b.trans (mom j).2
  rw [sub];apply (measureReal_iUnion_fintype_le _).trans
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>cost i)

private theorem marks_many {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ] (m:ℕ) {B:Set Ω} (meas:MeasurableSet B) :
    (Measure.pi (fun _:Fin m=>μ)).real {x:Fin m→Ω|∃i,x i∈B}≤m*μ.real B :=by
  let a:=Measure.pi (fun _:Fin m=>μ)
  let S(i:Fin m):Set (Fin m→Ω):=(fun x:Fin m→Ω=>x i)⁻¹' B
  have e:{x:Fin m→Ω|∃i,x i∈B}=⋃i,S i:=by ext x;simp [S]
  have r(i:Fin m): a.real (S i)=μ.real B:=by
    change ((Measure.pi fun _:Fin m=>μ) ((fun x:Fin m→Ω=>x i)⁻¹' B)).toReal=_
    cases m with
    | zero=>exact Fin.elim0 i
    | succ l=>
      have eq:(fun x:Fin (l+1)→Ω=>x i)⁻¹' B=(MeasurableEquiv.piFinSuccAbove (fun _:Fin (l+1)=>Ω) i)⁻¹' (B ×ˢ (univ:Set (Fin l→Ω))):=by ext x;simp
      rw [eq,(measurePreserving_piFinSuccAbove (fun _:Fin (l+1)=>μ) i).measure_preimage (meas.prod MeasurableSet.univ).nullMeasurableSet,Measure.prod_prod];simp [Measure.real]
  rw [e];apply (measureReal_iUnion_fintype_le _).trans_eq;simp [r,a] at *

/-- A marked row can be in any coordinate. With exactly one marked row, deleting it
from either orthant event leaves the same untruncated array and the same exposed face.
With a second mark, pay its independent probability. -/
theorem cross_coordinate_truncation {p m} (P:RowLaw p) (j:Fin p) (S:Set (Vec p)) {τ t q M:ℝ} (ht:2≤t)
    (hm:0<m) (mq:3≤q) (mM:0≤M) (mom:momentBound P q M) (std:standardRows P)
    (contains:∀x∈S,t≤x j):
    let μ:Measure (Vec p):=P;let d:=μ.real (rowMarks τ)
    (Measure.pi (fun _:Fin (m+1)=>μ)).real (trueEvent S ∆ cutEvent τ S) ≤
      ((m+1:ℕ):ℝ)*d*(4*exp (-endpointDecay M*(t^2-2))+m*d) :=by
  classical
  intro μ d
  let n:=m+1;let ν:=Measure.pi (fun _:Fin m=>μ);let ω:=Measure.pi (fun _:Fin (m+1)=>μ)
  let B:=rowMarks (p:=p) τ
  let u:=sqrt (t^2-1);let v:=sqrt (t^2-2)
  have pos:0≤t^2-1:=by nlinarith
  have ub:1<u:=(lt_sqrt (by norm_num)).mpr (by nlinarith)
  have ut:u<t:=(sqrt_lt' (by linarith)).mpr (by nlinarith)
  have ev:sqrt (u^2-1)=v:=by dsimp [u,v];rw [sq_sqrt pos];congr 1;ring
  have same(x:Vec p) (ok:x∉B):coordinateClip τ x=x:=by
    funext i;exact if_pos (le_of_not_gt (fun h=>ok ⟨i,h⟩))
  let T:Set (Rows m p):={x|v<abs (component x j)}
  let D:Set (Rows m p):={x|∃i,x i∈B}
  have mm:MeasurableSet B:=mark_meas τ
  have tme:MeasurableSet T:=by unfold T component columnNorm;apply measurableSet_lt measurable_const;fun_prop
  have dme:MeasurableSet D:=by
    have e:D=⋃i:Fin m,(fun x:Rows m p=>x i)⁻¹' B:=by ext x;simp [D]
    rw [e];exact MeasurableSet.iUnion fun i=>mm.preimage (measurable_pi_apply i)
  let E(i:Fin n):Set (Rows n p):=(MeasurableEquiv.piFinSuccAbove (fun _:Fin n=>Vec p) i)⁻¹' (B ×ˢ (T∪D))
  have ei(i:Fin n):ω.real (E i)=d*ν.real (T∪D):=by
    dsimp only [E,ω,ν,d,Measure.real];rw [(measurePreserving_piFinSuccAbove (fun _:Fin n=>μ) i).measure_preimage (mm.prod (tme.union dme)).nullMeasurableSet,Measure.prod_prod,ENNReal.toReal_mul]
  have inc: (trueEvent S ∆ cutEvent τ S)⊆⋃i,E i:=by
    intro x hd
    have had:∃i,x i∈B:=by
      by_contra! none
      have eq:(fun i=>coordinateClip τ (x i))=x:=funext (fun i=>same _ (none i))
      rcases hd with ⟨w,nw⟩|⟨w,nw⟩
      · apply nw;unfold cutEvent;simp only [Set.mem_setOf_eq,eq];exact w
      · apply nw;unfold cutEvent at w;simp only [Set.mem_setOf_eq,eq] at w;exact w
    obtain ⟨i,mi⟩:=had
    refine Set.mem_iUnion.mpr ⟨i,mi,?_⟩
    let Y:Rows m p:=fun l=>x (i.succAbove l)
    by_cases more:Y∈D
    · exact Or.inr more
    have ok(l:Fin m):coordinateClip τ (x (i.succAbove l))=x (i.succAbove l):=same _ (fun yy=>more ⟨l,yy⟩)
    have expose (W:Rows n p) (hit:(fun j=>component W j)∈S) (rest:∀l,W (i.succAbove l)=Y l):Y∈T:=by
      have g:u<root (fun i=>W i j):=ut.trans_le (contains _ hit)
      have z:=delete_one_crossing (fun i=>W i j) i ub g;rw [ev] at z
      simp_rw [rest] at z;exact z.trans_le (le_abs_self _)
    rcases hd with ⟨w,_⟩|⟨w,_⟩
    · exact Or.inl (expose x w (fun _=>rfl))
    · exact Or.inl (expose (fun i=>coordinateClip τ (x i)) w ok)
  have prob:ν.real (T∪D)≤4*exp (-endpointDecay M*(t^2-2))+m*d:=by
    have vp:0<v:=sqrt_pos.mpr (by nlinarith)
    have tval:=coordinate_tail hm P j mq mM mom std (h:=v) vp
    rw [show v^2=t^2-2 from sq_sqrt (by nlinarith)] at tval
    exact (measureReal_union_le _ _).trans (add_le_add tval (marks_many μ m mm))
  have sum:= (measureReal_mono (μ:=ω) inc).trans (measureReal_iUnion_fintype_le E)
  simp only [ei,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  exact sum.trans (by dsimp [n];nlinarith only [mul_le_mul_of_nonneg_left prob (show 0≤((m+1:ℕ):ℝ)*d by dsimp [d];positivity)])

end SelfNormalized.FixedDimension
