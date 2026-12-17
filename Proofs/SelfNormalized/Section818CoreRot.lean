import SelfNormalized.Section818Core
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2000000

variable {n p:ℕ} {M κ K c:ℝ} {P:ProbabilityMeasure (Vec p)}

open TwoSided

theorem mid_keep (s:Orient p) (x:Rows n p) (j:Fin p) (c:ℝ):
    rows s x∉omittedColumn c j ↔ x∉omittedColumn c j :=
  not_congr (omitted_iff s x j _ _ _ _)

/-- Rotation preserves the same event simultaneously over all signs. -/
theorem rotated_mid {Q:ℝ} (s:Orient p) (P:ProbabilityMeasure (Vec p))
    (x:Rows n p) (g:GoodMid P c Q x) : GoodMid (law s P) c Q (rows s x):=by
  let D:=logSize n p
  let m:ℝ:=truncOrder (rate n p)
  let mid:=c*√n/(m*√D)
  let z:=fun (i:Fin n) (j:Fin p)=>cut mid (x i j)/√n
  have eq(i j):cut mid (rows s x i j)/√n=pm (s j)*z i j:=by
    simp only [rows,reflect,cut_pm,mul_div_assoc,z]
  refine ⟨?_,?_,?_⟩
  · intro j l hj hl
    have sgn:
        (∑i,cut mid (rows s x i j)/√n * (cut mid (rows s x i l)/√n))=
        pm (s j)*pm (s l)*(∑i,z i j*z i l):=by
      rw [mul_sum]
      apply sum_congr rfl;intro i _
      rw [eq,eq];ring
    have ev:(∫y,y j*y l ∂(law s P:Measure (Vec p)))=
        pm (s j)*pm (s l)*(∫y,y j*y l ∂(P:Measure (Vec p))):=by
      unfold law
      rw [ProbabilityMeasure.toMeasure_map,integral_map (reflect_meas s).aemeasurable
        (by apply Measurable.aestronglyMeasurable;fun_prop),←integral_const_mul]
      apply integral_congr_ae;filter_upwards with y
      unfold reflect;ring
    rw [sgn,ev,←mul_sub,abs_mul,abs_mul,pm_abs,pm_abs,one_mul,one_mul]
    exact g.1 j l ((mid_keep ..).mp hj) ((mid_keep ..).mp hl)
  · intro j hj
    simp only [rows,reflect,cut_pm,abs_div,abs_mul,pm_abs,one_mul]
    simp only [←abs_div]
    exact g.2.1 j ((mid_keep ..).mp hj)
  · intro j hj
    simp only [rows,reflect,←mul_sum,mul_div_assoc,abs_mul,pm_abs,one_mul]
    rw [←mul_div_assoc]
    exact g.2.2 j ((mid_keep ..).mp hj)

end OrdinaryWildThreeHalves.EvenFit
