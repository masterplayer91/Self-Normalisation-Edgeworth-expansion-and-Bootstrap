import Wild45.Signed
import Wild45.Moments
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}


/- Second-moment control from the proof of Theorem 4.2. -/
theorem sample_row_preserving {α:Type*} [MeasurableSpace α] (Q:ProbabilityMeasure α) {n:ℕ} (i:Fin n):
    MeasurePreserving (fun x:Fin n→α=>x i) (sample Q n) (Q:Measure α):=by
  classical
  refine ⟨measurable_pi_apply _,?_⟩
  ext S hS;rw [Measure.map_apply (measurable_pi_apply _) hS]
  change (Measure.pi fun _:Fin n=>(Q:Measure α)) ((Function.eval i) ⁻¹' S)=_
  rw [←Set.univ_pi_update_univ,Measure.pi_pi]
  have id(j:Fin n):(Q:Measure α) (Function.update (fun _:Fin n=>Set.univ) i S j)=
      if j=i then (Q:Measure α) S else 1:=by by_cases h:j=i <;> simp [Function.update,h]
  simp only [id,Finset.prod_ite_eq',Finset.mem_univ,if_true]
/-- Second-moment identity for a partial average normalized by the *full*
sample size. The row law and the subset of observations are arbitrary. -/
theorem iid_block_fluctuation_sq {α:Type*} [MeasurableSpace α] (Q:ProbabilityMeasure α)
    {n:ℕ} [NeZero n] (I:Finset (Fin n)) (f:α→ℝ) (fm:Measurable f)
    (h2:Integrable (fun y=>f y^2) (Q:Measure α)):
    let m:=∫y,f y ∂(Q:Measure α)
    let v:=fun x:Fin n→α=>(∑i∈I,(f (x i)-m))/(n:ℝ)
    Integrable (fun x=>(v x)^2) (sample Q n) ∧
      (∫x,(v x)^2 ∂sample Q n)≤I.card*(∫y,f y^2 ∂(Q:Measure α))/(n:ℝ)^2:=by
  intro m v
  let μ:=sample Q n
  let g:=fun (i:Fin n)(x:Fin n→α)=>f (x i)
  have gm(i:Fin n):Measurable (g i):=fm.comp (measurable_pi_apply _)
  have push(i:Fin n):=sample_row_preserving (n:=n) Q i
  have single (w:α→ℝ) (wm:Measurable w) (i:Fin n):
      (∫x:Fin n→α,w (x i) ∂μ)=∫y,w y ∂(Q:Measure α):=by
    have z:=integral_map (μ:=μ) (show AEMeasurable (fun x:Fin n→α=>x i) μ from (measurable_pi_apply _).aemeasurable)
      (show AEStronglyMeasurable w _ from wm.aestronglyMeasurable)
    rw [(push i).map_eq] at z
    exact z.symm
  have g2(i:Fin n):MemLp (g i) 2 μ:=
    (memLp_two_iff_integrable_sq (gm i).aestronglyMeasurable).mpr
       ((push i).integrable_comp (fm.pow_const 2).aestronglyMeasurable |>.mpr h2)
  have ind0:iIndepFun (fun (i:Fin n) (x:Fin n→α)=>x i) μ:=by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i=> (measurable_pi_apply i).aemeasurable)).mpr
    change μ.map id=_
    rw [Measure.map_id]
    change Measure.pi (fun _:Fin n=>(Q:Measure α))=_
    apply congrArg Measure.pi
    funext i
    exact (push i).map_eq.symm
  have ind:iIndepFun g μ:=ind0.comp (fun _=>f) (fun _=>fm)
  have one(i:Fin n):variance (g i) μ≤∫y,f y^2 ∂(Q:Measure α):=by
    rw [variance_def' (g2 i)]
    change (∫x:Fin n→α,(f (x i))^2 ∂μ)-(∫x:Fin n→α,f (x i) ∂μ)^2≤_
    rw [single (fun y=>f y^2) (fm.pow_const _) i]
    linarith only [sq_nonneg (∫x:Fin n→α,f (x i) ∂μ)]
  let S: (Fin n→α)→ℝ:=∑i∈I,g i
  have s2:MemLp S 2 μ:=memLp_finset_sum' _ fun i _=>g2 i
  have smean:(∫x,S x ∂μ)=(I.card:ℝ)*m:=by
    simp only [S,Finset.sum_apply]
    rw [integral_finset_sum I (fun i _=>(g2 i).integrable one_le_two)]
    simp only [g,single f fm,Finset.sum_const,nsmul_eq_mul,m]
  have rows(x:Fin n→α):v x=(S x-(∫w,S w ∂μ))/n:=by
    dsimp only [v,S]
    rw [smean];simp only [Finset.sum_apply,g,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have vsum:variance S μ=∑i∈I,variance (g i) μ:=
    IndepFun.variance_sum (fun i _=>g2 i) (fun i _ j _ hj=>ind.indepFun hj)
  have gs:Integrable (fun x=>(S x-(∫y,S y ∂μ))^2) μ:= (s2.sub (memLp_const _)).integrable_sq
  constructor
  · simp_rw [rows,div_pow];exact gs.div_const _
  · simp_rw [rows,div_pow]
    rw [integral_div,←variance_eq_integral s2.aestronglyMeasurable.aemeasurable,vsum]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact (Finset.sum_le_sum fun i _=>one i).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

open OrdinaryWildThreeHalves.Section811

def scatter (z : Fin n → ℝ) (i : Fin n) (u : ℝ) :=
  (∑ j, (spike (amplitude u n) i z j 0)^2) / (n:ℝ)

def delta (z : Fin n → ℝ) := (∑ j, ((z j)^2-1)) / (n:ℝ)

theorem scatter_decomp (z : Fin n → ℝ) (i : Fin n) (u : ℝ) :
    scatter z i u - (1+u^2) = delta z + (2*u/√n)*z i := by
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have sp : 0 < √(n:ℝ) := by positivity
  have row (j : Fin n) : (spike (amplitude u n) i z j 0)^2 =
      z j ^ 2 + if j=i then 2*amplitude u n*z i+(amplitude u n)^2 else 0 := by
    by_cases h : j=i <;> simp [spike,h] <;> ring
  unfold scatter delta
  simp_rw [row]
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _),sum_sub_distrib,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have ee : (2*u/√(n:ℝ))*z i = 2*amplitude u n*z i/n := by
    unfold amplitude
    field_simp
    nlinarith [congrArg (fun t => 2*u*z i*t) (Real.sq_sqrt np.le)]
  rw [ee,amplitude,mul_pow,Real.sq_sqrt np.le]
  field_simp
  ring

def m4 := ∫ z, (z^2)^2 ∂N01

theorem scatter_tail (i : Fin n) (u : ℝ) (dp : 0 < d) :
    (gaussianColumn n).real {z | d ≤ |scatter z i u - (1+u^2)|} ≤
      ((2*m4+8*u^2)/d^2)/n := by
  have np0 := Nat.zero_lt_of_lt i.isLt
  letI : NeZero n := ⟨np0.ne'⟩
  have np : 0 < (n:ℝ) := by positivity
  let Q : ProbabilityMeasure ℝ := ⟨N01,inferInstance⟩
  have fourth : Integrable (fun z => (z^2)^2) N01 := by
    refine (gauss_pow_exp_integrable 4 0).norm.congr (ae_of_all _ fun z => ?_)
    simp [Complex.norm_real]
    rw [show 4=2*2 by rfl, pow_mul, sq_abs]
  have h := iid_block_fluctuation_sq Q (Finset.univ : Finset (Fin n)) (fun z => z^2)
    (by fun_prop) fourth
  simp only [Q, ProbabilityMeasure.coe_mk,N01,gauss_sq_integral,card_univ,Fintype.card_fin] at h
  have dv : Integrable (fun z => (delta z)^2) (gaussianColumn n) := h.1
  have de : (∫ z, (delta z)^2 ∂gaussianColumn n) ≤ (n:ℝ)*m4/n^2 := h.2
  have row : MeasurePreserving (fun z => z i) (gaussianColumn n) N01 := sample_row_preserving Q i
  have zi : Integrable (fun z => (z i)^2) (gaussianColumn n) :=
    (row.integrable_comp (by fun_prop : Measurable (fun z : ℝ => z^2)).aestronglyMeasurable).mpr normal_i2
  have ze : (∫ z, (z i)^2 ∂gaussianColumn n) = 1 :=
    by
      have e := integral_map (μ:=gaussianColumn n) row.measurable.aemeasurable
        (by fun_prop : Measurable (fun z : ℝ => z^2)).aestronglyMeasurable
      rw [row.map_eq,gauss_sq_integral] at e
      exact e.symm
  let f := fun z : Fin n → ℝ => 2 * delta z ^ 2 + (8*u^2/n) * (z i)^2
  have fi : Integrable f (gaussianColumn n) :=
    (dv.const_mul 2).add (zi.const_mul (8*u^2/n))
  have dom (z : Fin n → ℝ) : (scatter z i u - (1+u^2))^2 ≤ f z := by
    rw [scatter_decomp]
    have cr : 2*((2*u/√(n:ℝ))*z i)^2 = (8*u^2/n)*(z i)^2 := by
      rw [mul_pow,div_pow,Real.sq_sqrt np.le];ring
    unfold f
    rw [←cr]
    nlinarith [sq_nonneg (delta z - (2*u/√(n:ℝ))*z i)]
  have bd := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun z => (sq_nonneg _).trans (dom z)) fi (d^2)
  apply le_trans (measureReal_mono (show {z | d ≤ |scatter z i u - (1+u^2)|} ⊆
      {z | d^2 ≤ f z} from fun z hz => (pow_le_pow_left₀ dp.le hz 2).trans
        (by rw [sq_abs]; exact dom z)))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos dp)
  refine bd.trans ?_
  unfold f
  rw [integral_add (dv.const_mul 2) (zi.const_mul (8*u^2/n)),integral_const_mul,integral_const_mul,ze]
  refine (add_le_add (mul_le_mul_of_nonneg_left de (by norm_num : (0:ℝ) ≤ 2)) le_rfl).trans ?_
  apply le_of_eq
  field_simp
  ring

end Wild45
#print axioms Wild45.scatter_tail
