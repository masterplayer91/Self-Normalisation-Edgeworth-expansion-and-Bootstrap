import FixedRawDeletion
open MeasureTheory Set Real
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.FixedDimension
open Specification Experiments EndpointVariance CoarseSample

def tangentVector {p} (τ t:Vec p) (r:ℝ) (x:Vec p) : Vec p:=fun j=>
  let v:=truncate (τ j) (x j)
  r*(v-t j*r/2*(v^2-1))

private theorem tvec_bound {r h τ x t:ℝ} (r0:0<r) (h1:1≤h) (tp:1≤τ) (tx:0≤t) (th:t≤h) (cap:r*h*τ=1):
    |r*(truncate τ x-t*r/2*((truncate τ x)^2-1))|≤2 :=by
  let v:=truncate τ x
  have vt:|v|≤τ:=by dsimp [v,truncate];split_ifs with z <;> simp [z,show 0≤τ by linarith]
  have sq:v^2≤τ^2:= by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) vt 2
  have vv:|v^2-1|≤τ^2:=by rw [abs_le];constructor <;> nlinarith [sq_nonneg v]
  have hn:0≤r*τ:=by positivity
  have b1:t*r*τ≤1:=by nlinarith only [cap,mul_le_mul_of_nonneg_right th hn]
  have rt:r*τ≤1:=by nlinarith only [cap,mul_le_mul_of_nonneg_right h1 hn]
  have cp:0≤t*r/2:=by positivity
  have bound:=mul_le_mul_of_nonneg_left vv cp
  have ax: |t*r/2*(v^2-1)|≤τ:=by rw [abs_mul,abs_of_nonneg cp];nlinarith only [bound,mul_le_mul_of_nonneg_right b1 (show 0≤τ by linarith only [tp]),tp]
  have ab:=abs_sub v (t*r/2*(v^2-1))
  rw [abs_mul,abs_of_pos r0];nlinarith only [mul_le_mul_of_nonneg_left (show |v-t*r/2*(v^2-1)|≤2*τ by linarith only [vt,ax,ab]) r0.le,rt]

/-- Couple native scalar cutoffs to one common cutoff in the linearized
orthant. The maximal-threshold coordinate is identical under both procedures,
and the real tilt on it absorbs the probability of a row marked elsewhere. -/
theorem native_to_common {p m:ℕ} (P:RowLaw p) (τ t:Vec p) (j:Fin p) (S:Set (Vec p))
    {r h τ₀:ℝ} (rp:0<r) (hp:1≤h) (tp:1≤τ₀) (cap:r*h*τ₀=1) (tj:0≤t j) (th:t j≤h)
    (sameτ:τ j=τ₀) (small:∀i,τ₀≤τ i) (contains:∀x∈S,t j≤x j)
    (L:ℝ) (mg:(∫y,exp (tangentVector τ t r y j) ∂(P:Measure (Vec p)))≤exp L):
    let μ:Measure (Vec p):=P;let d:=μ.real (rowMarks τ₀)
    let f:=tangentVector τ t r;let g:=tangentVector (fun _=>τ₀) t r
    let take: (Vec p→Vec p)→Set (Rows (m+1) p):=fun F=>{x|(fun z=>∑i,F (x i) z)∈S}
    (Measure.pi (fun _:Fin (m+1)=>μ)).real (take f ∆ take g)≤((m+1:ℕ):ℝ)*d*exp (m*L+2-t j) :=by
  classical
  intro μ d f g take
  let ω:=Measure.pi (fun _:Fin (m+1)=>μ);let ν:=Measure.pi (fun _:Fin m=>μ)
  let B:=rowMarks (p:=p) τ₀
  have bm:MeasurableSet B:=by
    have e:B=⋃i:Fin p,{x:Vec p|τ₀<abs (x i)}:=by ext x;simp [B,rowMarks]
    rw [e];exact MeasurableSet.iUnion fun i=>measurableSet_lt measurable_const (measurable_pi_apply i).abs
  have fix(x:Vec p) (clean:x∉B): f x=g x :=by
    funext i;have raw:|x i|≤τ₀:=le_of_not_gt (fun b=>clean ⟨i,b⟩)
    simp [f,g,tangentVector,truncate,raw,raw.trans (small i)]
  have jfixed(x:Vec p):f x j=g x j:=by simp [f,g,tangentVector,sameτ]
  have fj(x:Vec p):f x j≤2:=by
    apply (le_abs_self _).trans
    change |r*(truncate (τ j) (x j)-t j*r/2*((truncate (τ j) (x j))^2-1))| ≤ _
    rw [sameτ];exact tvec_bound rp hp tp tj th cap
  have mf:Measurable (fun x:Vec p=>f x j):=by
    have m:Measurable (fun x:Vec p=>truncate (τ j) (x j)):= (measurable_pi_apply j).ite (measurableSet_le (measurable_pi_apply j).abs measurable_const) measurable_const
    dsimp [f,tangentVector];fun_prop
  let E:Set (Rows m p):={x|t j-2≤∑i,f (x i) j}
  have em:MeasurableSet E:=measurableSet_le measurable_const (Finset.measurable_sum _ fun i _=>mf.comp (measurable_pi_apply i))
  have bound:ν.real E≤exp (m*L+2-t j):=by
    apply (iid_chernoff μ m (fun x=>f x j) mf fj mg (t j-2)).trans_eq;congr 1;ring
  let W (i:Fin (m+1)):Set (Rows (m+1) p):=(MeasurableEquiv.piFinSuccAbove (fun _:Fin (m+1)=>Vec p) i)⁻¹' (B ×ˢ E)
  have pw(i:Fin (m+1)):ω.real (W i)=d*ν.real E:=by
    dsimp only [W,ω,ν,d,Measure.real];rw [(measurePreserving_piFinSuccAbove (fun _:Fin (m+1)=>μ) i).measure_preimage (bm.prod em).nullMeasurableSet,Measure.prod_prod,ENNReal.toReal_mul]
  have inc:take f ∆ take g ⊆ ⋃i,W i:=by
    intro x dx
    have someBad:∃i,x i∈B:=by
      by_contra! noBad
      have eq(xi:Fin (m+1)):f (x xi)=g (x xi):=fix _ (noBad xi)
      have e:(fun z=>∑i,f (x i) z)=(fun z=>∑i,g (x i) z):=by simp_rw [eq]
      rcases dx with ⟨ha,hn⟩|⟨ha,hn⟩ <;> exact hn (by dsimp [take] at *;simpa only [e] using ha)
    obtain ⟨i,yi⟩:=someBad
    have hit:t j≤∑k,f (x k) j:=by
      rcases dx with ⟨ha,_⟩|⟨ha,_⟩
      · exact contains _ ha
      · simpa only [jfixed] using (show t j≤∑k,g (x k) j from contains _ ha)
    refine mem_iUnion.mpr ⟨i,yi,?_⟩
    change t j-2≤∑ k,f (x (i.succAbove k)) j
    rw [Fin.sum_univ_succAbove (fun k=>f (x k) j) i] at hit
    linarith [fj (x i)]
  have ub:=(measureReal_mono (μ:=ω) inc).trans (measureReal_iUnion_fintype_le W)
  simp only [pw,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ub
  exact ub.trans (by nlinarith only [mul_le_mul_of_nonneg_left bound (show 0≤((m+1:ℕ):ℝ)*d by dsimp [d];positivity)])
end SelfNormalized.FixedDimension
