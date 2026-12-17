import SelfNormalized.Section820BandLocal
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip EvenFit
set_option maxHeartbeats 1800000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U:ℝ}

/-- A perturbation of the columns of J can be charged to their Euclidean
energy. Small rows at radius A transfer to radius R. No bound on entries
of the other columns is needed. -/
theorem active_spec_transfer [NeZero n] (J:Fin k↪Fin p) (X Y:Rows n p)
    {A R top H:ℝ} (kk:1≤(k:ℝ)) (ar:2*(A+1)≤R) (tp:0≤top)
    (rt:R*(k:ℝ)^2≤top^2) (spec:X∉spectralFailure κ A top k)
    (diff:∀i j, |X i (J j)-Y i (J j)|≤H)
    (hi:H^2≤1) (lo:(k:ℝ)*H^2≤κ/8) (v:Vec k):
    (κ/4)/2*energy v≤∑i∈activeRows J (R*(k:ℝ)^2) Y,(project (cutCore top J Y) v i)^2:=by
  let I:=activeRows J (A*(k:ℝ)^2) X
  let T:=activeRows J (R*(k:ℝ)^2) Y
  let f:=project (cutCore top J X) v
  let g:=project (cutCore top J Y) v
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have vn:0≤energy v:=sum_nonneg fun _ _=>sq_nonneg _
  have sq(i:Fin n):(∑j,(X i (J j)-Y i (J j))^2)≤k*H^2:=by
    have s:=sum_le_sum (s:=univ) fun j _=>pow_le_pow_left₀ (abs_nonneg _) (diff i j) 2
    simpa only [sq_abs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using s
  have sub:I⊆T:=by
    intro i ci
    have x:(∑j,(X i (J j))^2)≤A*(k:ℝ)^2:=(mem_filter.mp ci).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have d:=sum_le_sum (s:=univ) fun j _=>
      show (Y i (J j))^2≤2*((X i (J j))^2+(X i (J j)-Y i (J j))^2) by
        linarith only [sq_nonneg (2*X i (J j)-Y i (J j))]
    rw [←mul_sum,sum_add_distrib] at d
    have y: k*H^2 ≤ (k:ℝ)^2:=
      (mul_le_mul_of_nonneg_left (hi.trans kk) (Nat.cast_nonneg _)).trans_eq (pow_two _).symm
    apply d.trans
    exact (mul_le_mul_of_nonneg_left (add_le_add x ((sq i).trans y))
      (by norm_num : (0:ℝ)≤2)).trans ((show (2:ℝ)*(A*k^2+(k:ℝ)^2)=2*(A+1)*k^2 by ring).le.trans
        (mul_le_mul_of_nonneg_right ar (sq_nonneg _)))
  have at':A*(k:ℝ)^2≤top^2:=by
    have hs:0≤(k:ℝ)^2:=sq_nonneg _
    linarith only [mul_le_mul_of_nonneg_right ar hs,rt,hs,sq_nonneg top]
  have point (i:Fin n) (ci:i∈I):(f i-g i)^2≤(κ/8*energy v)/n:=by
    have x(j:Fin k):|X i (J j)|≤top:=abs_le_of_sq_le_sq
      ((single_le_sum (s:=univ) (f:=fun a=>X i (J a)^2) (fun _ _=>sq_nonneg _) (mem_univ j)).trans
        (((mem_filter.mp ci).2).trans at')) tp
    have y(j:Fin k):|Y i (J j)|≤top:=abs_le_of_sq_le_sq
      ((single_le_sum (s:=univ) (f:=fun a=>Y i (J a)^2) (fun _ _=>sq_nonneg _) (mem_univ j)).trans
        (((mem_filter.mp (sub ci)).2).trans rt)) tp
    let d:Vec k:=fun j=>X i (J j)-Y i (J j)
    have eq:f i-g i=(∑j,d j*v j)/√n:=by
      unfold f g project cutCore
      rw [←sum_sub_distrib,sum_div]
      refine sum_congr rfl fun j _=>?_
      rw [cut,if_pos (x j),cut,if_pos (y j)];dsimp [d];ring
    rw [eq,div_pow,sq_sqrt np.le]
    apply div_le_div_of_nonneg_right _ np.le
    exact (sum_mul_sq_le_sq_mul_sq univ d v).trans
      (mul_le_mul_of_nonneg_right ((sq i).trans lo) vn)
  have pay:(∑i∈I,(f i-g i)^2)≤κ/8*energy v:=by
    have s:=sum_le_sum (s:=I) point
    rw [sum_const,nsmul_eq_mul] at s
    have ic:(I.card:ℝ)≤n:=by exact_mod_cast (show I.card≤n by simpa using card_le_univ I)
    have kp:0≤κ:=by linarith only [lo,mul_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k) (sq_nonneg H)]
    exact s.trans ((mul_le_mul_of_nonneg_right ic (by positivity)).trans_eq
      (mul_div_cancel₀ _ np.ne'))
  have fs:(κ/2)*energy v≤∑i∈I,f i^2:=le_of_not_gt fun e=>spec ⟨J,v,e⟩
  have cmp:=sum_le_sum (s:=I) fun i _=>
    show f i^2 ≤ 2*(g i^2+(f i-g i)^2) by linarith only [sq_nonneg (2*g i-f i)]
  rw [←mul_sum,sum_add_distrib] at cmp
  have add:(∑i∈I,g i^2)≤∑i∈T,g i^2:=sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>sq_nonneg _)
  change _≤∑i∈T,g i^2
  linarith only [fs,cmp,pay,add]

end OrdinaryWildThreeHalves.EvenFit.One
