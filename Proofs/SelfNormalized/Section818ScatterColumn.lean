import SelfNormalized.Section818RealWindow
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

structure Design (D A:ℝ) (d:Vec n):Prop where
  sq:(∑i,d i^2)≤A
  center:|(∑i,d i^2)-1|≤A/D
  cube:(∑i,|d i|^3)≤A/(√D)^3
  cap:∀i,|d i|≤A/√D

def colBound (Q c:ℝ):=1+(centerLoss Q c + 8*c^2)+8*(Q+c^3)+2*c

theorem colBound_pos (qp:0<Q) (cp:0<c):0<colBound Q c:=by
  unfold colBound centerLoss;positivity

theorem square_diff {a b:Vec n} {R:ℝ} (rp:0≤R)
    (h:(∑i,|a i-b i|)≤R ∧ ∀i,|a i|≤R ∧ |b i|≤R):
    |(∑i,a i^2)-(∑i,b i^2)|≤2*R^2 :=by
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have m i:|a i^2-b i^2|≤(R+R)*|a i-b i|:=by
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le ..).trans
      (add_le_add (h.2 i).1 (h.2 i).2)) (abs_nonneg _)
  refine (sum_le_sum (s:=univ) (fun i _=>m i)).trans ?_
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left h.1 (by positivity)).trans_eq (by ring)

theorem third_discard [NeZero n] {x:Vec n} {hi mid lo h:ℝ} (hp:0≤hi)
    (ret:¬omitted x lo mid hi h):
    (∑i,|x i/√n|^3) ≤ (∑i,|cut mid (x i)/√n|^3)+(hi/√n)^3:=by
  let g:=fun i=>|(x i-cut mid (x i))/√n|
  have e i:|x i/√n|^3=|cut mid (x i)/√n|^3+g i^3:=by
    unfold g cut
    split <;>simp
  have hi':(∑i,g i)≤hi/√n:=by
    simp only [g,abs_div,abs_of_nonneg (sqrt_nonneg _),←sum_div]
    exact div_le_div_of_nonneg_right (retained_mid_residual _ hp ret) (sqrt_nonneg _)
  simp_rw [e,sum_add_distrib]
  apply add_le_add le_rfl
  have e₁ i:g i^3≤g i*(hi/√n)^2:=by
    have q:g i≤hi/√n:=(single_le_sum (f:=g) (fun _ _=>abs_nonneg _) (mem_univ i)).trans hi'
    rw [pow_succ' (g i) 2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) q 2) (abs_nonneg _)
  refine (sum_le_sum (s:=univ) (fun i _=>e₁ i)).trans ?_
  rw [←sum_mul,pow_succ' (hi/√n) 2]
  exact mul_le_mul_of_nonneg_right hi' (sq_nonneg _)

theorem centered_third [NeZero n] (x:Rows n p) (J:Fin k→Fin p) (j:Fin k):
    (∑i,|centeredDesign J x i j|^3)≤8*∑i,|x i (J j)/√n|^3:=by
  refine le_trans ?_ (centered_column_cubic (fun i=>x i (J j)/√n))
  refine le_of_eq (sum_congr rfl (fun i _=>?_))
  rw [←sum_div]
  unfold centeredDesign
  congr 2;ring

end Scatter

end OrdinaryWildThreeHalves.EvenFit
