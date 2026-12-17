import SelfNormalized.Section818ScatterColumn
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ c t D Q L H:ℝ}
namespace Scatter
open SelfNormalized.WildFitted (cubicPhase)
open SelfNormalized.Cramer (phi)
variable {A r T σ:ℝ}

def coeff (x:Rows n p) (j:Fin p) : Vec n:=fun i=>centeredDesign (fun _:Fin 1=>j) x i 0

theorem retained_design [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)} {K:ℝ}
    (data:dataClass P M κ K) {x:Rows n p} (g:GoodMid P c Q x)
    (cp:0<c) (cu:c≤1) (qp:0<Q) (ru:rate n p≤1) (j:Fin p) (keep:x∉omittedColumn c j):
    Design (logSize n p) (colBound Q c) (coeff x j):=by
  let D:=logSize n p
  let m:ℝ:=truncOrder (rate n p)
  let lo:=c*√n/(m*D)
  let mid:=c*√n/(m*√D)
  let hi:=c*√n/√D
  let y:=middleRows mid x
  let J:Fin 1→Fin p:=fun _=>j
  have dd:1≤D:=logSize_ge_one n p
  have dp:=zero_lt_one.trans_le dd
  have pn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hp:0≤hi:=by unfold hi;positivity
  have ret:¬omitted (fun i=>x i j) lo mid hi (1/(m*D)):=keep
  have he:hi/√n=c/√D:=by unfold hi;field_simp;ring
  have hf:2*hi/√n=2*c/√D:=by rw [mul_div_assoc,he,mul_div_assoc]
  have b:=mid_compare (x:=x) J hp (fun _=>ret) 0
  have a:=square_diff (by positivity:0≤2*hi/√n)
    (a:=coeff x j) (b:=coeff y j) b
  have mm:1≤m:=(midScale (n:=n) (p:=p) cp cu ru).1
  have m1:1≤truncOrder (rate n p):=by unfold m at mm;exact_mod_cast mm
  have e:=mid_gram g cp qp.le J (fun _=>keep) le_rfl m1 ru 0 0
  have d:pop J P 0 0=1:=pop_diag data J _
  have ey:(∑i,coeff y j i ^2)=(raw J y - outer (av J y)) 0 0:=by
    simp only [sq];exact cross_center J y 0 0
  have ey':|(∑i,coeff y j i^2)-1| ≤ centerLoss Q c/D:=by
    rw [ey,←d]
    simpa only [Pi.sub_apply,Nat.cast_one,one_mul] using e
  have q:|(∑i,coeff x j i^2)-1|≤ (centerLoss Q c+8*c^2)/D:=by
    refine (abs_sub_le _ (∑i,coeff y j i^2) _).trans ((add_le_add a ey').trans_eq ?_)
    rw [hf,div_pow,sq_sqrt dp.le];ring
  have qq:0≤centerLoss Q c+8*c^2:=by unfold centerLoss;positivity
  have upper:0≤8*(Q+c^3):=by positivity
  refine ⟨?_,q.trans (div_le_div_of_nonneg_right ?_ dp.le),?_,?_⟩
  · have h:=(abs_le.mp q).2.trans (div_le_self qq dd)
    unfold colBound;linarith only [h,upper,cp]
  · unfold colBound;linarith only [upper,cp]
  · have cost: (∑i,|cut mid (x i j)/√n|^3) ≤ Q/(√D)^3:=by
      refine (g.2.1 j keep).trans (div_le_div_of_nonneg_left qp.le
        (by positivity) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ mm)))
    refine (centered_third x J 0).trans (mul_le_mul_of_nonneg_left
      (third_discard hp ret) (by norm_num : (0:ℝ)≤8) |>.trans ?_)
    rw [he,div_pow]
    refine (mul_le_mul_of_nonneg_left (add_le_add cost le_rfl)
      (by norm_num:(0:ℝ)≤8)).trans ?_
    rw [←add_div,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by unfold colBound;linarith only [qq,cp]) (by positivity)
  · intro i
    exact ((b.2 i).1.trans_eq hf).trans (div_le_div_of_nonneg_right
      (by unfold colBound;linarith only [qq,upper]) (sqrt_nonneg _))

end Scatter

end OrdinaryWildThreeHalves.EvenFit
