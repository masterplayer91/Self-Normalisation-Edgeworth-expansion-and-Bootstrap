import NativeMaskScore
import TrueReservoirCount
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal Classical
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open EmpiricalReservoir
variable {S W:Type*}[NormedAddCommGroup S][NormedSpace ℝ S][Fintype W]

/-- Keep the smooth proxy only on positive-count masks. An exceptional mask costs
its sampling probability even when its underlying empirical law has atoms. -/
theorem mask_mixing (w:W→ℝ)(wp:∀i,0≤w i)(total:∑i,w i=1)(I:W→Prop)(r:ℕ)(R H:W→S→ℝ)
    (K D:ℝ)(kp:0≤K)(dp:0≤D)(rp:∀i s,0≤R i s ∧ R i s≤1)
    (positive:∀i,I i → (∀s,0≤H i s ∧ H i s≤1) ∧ ContDiff ℝ r (H i) ∧
       (∀s (j:ℕ),j≤r→‖iteratedFDeriv ℝ j (H i) s‖≤K) ∧ ∀s,|R i s-H i s|≤D):
    let Q:=fun s=>∑i,w i*(if I i then H i s else 0)
    (∀s,0≤Q s ∧ Q s≤1) ∧ ContDiff ℝ r Q ∧ (∀s (j:ℕ),j≤r→‖iteratedFDeriv ℝ j Q s‖≤K) ∧
    ∀s,|(∑i,w i*R i s)-Q s|≤D+∑i,if I i then 0 else w i:=by
  classical
  intro Q
  let F:=fun i:W=>if I i then H i else (fun _=>0)
  have df(i):ContDiff ℝ r (F i):=by by_cases h:I i <;> simp only [F,h,if_true,if_false];exact (positive i h).2.1;exact contDiff_const
  have fb(i)(s:S):0≤F i s ∧ F i s≤1:=by by_cases h:I i <;> simp only [F,h,if_true,if_false];exact (positive i h).1 s;norm_num
  have jb(i)(s:S)(j:ℕ)(jr:j≤r):‖iteratedFDeriv ℝ j (F i) s‖≤K:=by
    by_cases h:I i
    · simpa [F,h] using (positive i h).2.2.1 s j jr
    · simp only [F,h,if_false]
      by_cases z:j=0
      · subst j;simpa only [norm_iteratedFDeriv_zero,norm_zero] using kp
      · rw [iteratedFDeriv_const_of_ne z];simp [kp]
  have eqn:Q=fun s=>∑i,w i • F i s:=by funext s;apply sum_congr rfl;intro i _;by_cases h:I i <;>simp [Q,F,h,smul_eq_mul]
  have wd(i):ContDiff ℝ r (fun s=>w i • F i s):=contDiff_const.smul (df i)
  rw [eqn];refine ⟨?_,ContDiff.sum (fun i _=>wd i),?_,?_⟩
  · intro s
    change 0≤∑i,w i*(F i s) ∧ (∑i,w i*F i s)≤1
    exact ⟨sum_nonneg (fun i _=>mul_nonneg (wp i) (fb i s).1),(sum_le_sum (fun i _=>mul_le_of_le_one_right (wp i) (fb i s).2)).trans_eq total⟩
  · intro s j jr
    have e:=congrFun (iteratedFDeriv_sum (u:=univ) (f:=fun i s=>w i • F i s) (fun i _=>(wd i).of_le (by exact_mod_cast jr))) s
    rw [e];simp only [Finset.sum_apply]
    apply (norm_sum_le _ _).trans
    calc _≤∑i,w i*K:=by
          apply sum_le_sum;intro i _
          rw [iteratedFDeriv_const_smul_apply' ((df i).of_le (by exact_mod_cast jr)).contDiffAt]
          have sb:=norm_smul (w i) (iteratedFDeriv ℝ j (F i) s);rw [Real.norm_eq_abs,abs_of_nonneg (wp i)] at sb
          exact sb.le.trans (mul_le_mul_of_nonneg_left (jb i s j jr) (wp i))
         _=K:=by rw [←sum_mul,total,one_mul]
  · intro s
    change |(∑i,w i*R i s)-∑i,w i*F i s|≤_
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc _≤∑i,(w i*D+(if I i then 0 else w i)):=by
          apply sum_le_sum;intro i _
          rw [←mul_sub,abs_mul,abs_of_nonneg (wp i)]
          by_cases h:I i
          · simp only [F,h,if_true,add_zero];exact mul_le_mul_of_nonneg_left ((positive i h).2.2.2 s) (wp i)
          · simp only [F,h,if_false,sub_zero,abs_of_nonneg (rp i s).1]
            linarith [mul_nonneg (wp i) dp,mul_le_of_le_one_right (wp i) (rp i s).2]
         _=_:=by rw [sum_add_distrib,←sum_mul,total,one_mul]
end SelfNormalized.EmpiricalOrdinary.AnyBand
