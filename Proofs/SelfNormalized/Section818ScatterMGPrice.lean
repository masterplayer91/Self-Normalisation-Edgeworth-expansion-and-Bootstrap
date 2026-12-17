import SelfNormalized.Section818ScatterMGDef
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Scatter
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2000000

variable {n:ℕ} {ν:ProbabilityMeasure ℝ} {A B D L σ t r:ℝ}

variable {d:Vec n}

theorem row_sizes (an:0≤A) (ln:0≤L) (dp:1≤D) (sp:0<σ)
    (cap:∀i,|d i|≤A/√D)
    (price:((∑i,d i^2)-1)^2+D*(∑i,d i^4)≤σ^2)
    (ts:|t|≤L*√D) (rs:|r|≤L*(D+1/σ)) (i:Fin n):
    |t*d i| ≤ capSize A L ∧ |r*d i^2| ≤capSize A L:=by
  have dd:=zero_lt_one.trans_le dp
  have sd:=sqrt_pos.mpr dd
  constructor
  · rw [abs_mul]
    refine (mul_le_mul ts (cap i) (abs_nonneg _) (by positivity)).trans ?_
    unfold capSize
    exact (show L*√D*(A/√D)=L*A by field_simp;ring).le.trans (le_add_of_nonneg_right (by positivity))
  · rw [abs_mul,abs_of_nonneg (sq_nonneg (d i))]
    have dc:=pow_le_pow_left₀ (abs_nonneg _) (cap i) 2
    rw [sq_abs,div_pow,sq_sqrt dd.le,le_div_iff₀ dd] at dc
    have q:(d i)^4 ≤ (∑i,d i^4):=
      single_le_sum (f:=fun j=>d j^4) (fun _ _=>by positivity) (mem_univ _)
    have w: (∑i,d i^4) ≤ σ^2:=(le_mul_of_one_le_left
      (by positivity:0≤∑i,d i^4) dp).trans ((le_add_of_nonneg_left (sq_nonneg _)).trans price)
    have f:(d i)^2 ≤ σ:=by
      apply le_of_sq_le_sq _ sp.le
      rw [←pow_mul];exact q.trans w
    refine (mul_le_mul_of_nonneg_right rs (sq_nonneg _)).trans ?_
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg ln an):L*(A^2+1)≤capSize A L)
    rw [mul_assoc,add_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add ((mul_comm ..).le.trans dc) ?_) ln
    rw [one_div,inv_mul_eq_div];exact (div_le_one sp).mpr f

theorem scatter_fourth (dp:1≤D) (an:0≤A) (cube:(∑i,|d i|^3)≤A/(√D)^3)
    (cap:∀i,|d i|≤A/√D) :
    D^2*(∑i,d i^4) ≤ A^2:=by
  have dd:=zero_lt_one.trans_le dp
  have sd:=sqrt_pos.mpr dd
  have q:(∑i,d i^4)≤A/√D*(∑i,|d i|^3):=by
    rw [mul_sum]
    refine sum_le_sum fun i _=>?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (cap i) (by positivity))
    rw [←pow_succ',show |d i|^4=d i^4 by simpa using Even.pow_abs (n:=4) (by decide) (d i)]
  refine (mul_le_mul_of_nonneg_left (q.trans (mul_le_mul_of_nonneg_left cube (by positivity)))
    (sq_nonneg D)).trans_eq ?_
  rw [show (√D)^3=D*√D by rw [pow_succ,sq_sqrt dd.le]]
  field_simp
  ring_nf
  rw [sq_sqrt dd.le];ring

theorem scatter_cross (dp:1≤D) (an:0≤A) (sp:0<σ)
    (sqe:(∑i,d i^2)≤A)
    (price:((∑i,d i^2)-1)^2+D*(∑i,d i^4)≤σ^2):
    √D*(∑i,|d i|^3) ≤ √A*σ:=by
  have dd:=zero_lt_one.trans_le dp
  have h:=sum_mul_sq_le_sq_mul_sq univ (fun i=>|d i|) (fun i=>|d i|^2)
  simp only [←pow_succ',←pow_mul,show 2*2=4 by decide,sq_abs,
    fun i:Fin n=>show |d i|^4=d i^4 by simpa using Even.pow_abs (n:=4) (by decide) (d i)] at h
  rw [show (∑i,|d i| *d i^2)=(∑i,|d i|^3) by apply sum_congr rfl;intro i _;rw [←sq_abs (d i)];ring] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt dd.le,mul_pow (√A),sq_sqrt an]
  apply (mul_le_mul_of_nonneg_left h dd.le).trans
  rw [mul_left_comm]
  exact mul_le_mul sqe ((le_add_of_nonneg_left (sq_nonneg _)).trans price)
    (by positivity) an

end OrdinaryWildThreeHalves.EvenFit.Scatter
