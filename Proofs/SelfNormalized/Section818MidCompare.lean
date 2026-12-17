import SelfNormalized.Section817FitDirect
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H:ℝ}

def middleRows (d:ℝ) (x:Rows n p):Rows n p:=fun i j=>cut d (x i j)

theorem total_displacement [NeZero n] {x y:Vec n} {T:ℝ} (s:(∑i,|x i-y i|)≤T):
    (∑i,|(x i-(∑r,x r)/(n:ℝ))/√n-(y i-(∑r,y r)/(n:ℝ))/√n|) ≤ 2*T/√n:=by
  let e:=((∑r,x r)-(∑r,y r))/(n:ℝ)
  have pn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have ne:(n:ℝ)*|e|≤T:=by
    rw [show e=(∑r,(x r-y r))/(n:ℝ) by simp [e,sum_sub_distrib],
      abs_div,abs_of_pos pn,mul_div_cancel₀ _ pn.ne']
    exact (abs_sum_le_sum_abs ..).trans s
  have a i:|(x i-(∑r,x r)/(n:ℝ))/√n-(y i-(∑r,y r)/(n:ℝ))/√n| ≤
      (|x i-y i|+|e|)/√n:=by
    rw [←sub_div,sub_sub_sub_comm,←sub_div,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (abs_sub ..) (sqrt_nonneg _)
  refine (sum_le_sum (s:=univ) (fun i _=>a i)).trans ?_
  rw [←sum_div,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact div_le_div_of_nonneg_right (by linarith only [s,ne]) (sqrt_nonneg _)

theorem centered_max [NeZero n] {x:Vec n} {T:ℝ} (s:∀i,|x i|≤T) (i:Fin n):
    |(x i-(∑r,x r)/(n:ℝ))/√n| ≤ 2*T/√n:=by
  have pn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  rw [abs_div,abs_of_nonneg (sqrt_nonneg _)]
  refine div_le_div_of_nonneg_right ((abs_sub ..).trans ?_) (sqrt_nonneg _)
  have b:= (abs_sum_le_sum_abs x univ).trans (sum_le_sum (s:=univ) (fun j _=>s j))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  rw [abs_div,abs_of_pos pn]
  linarith only [s i,(div_le_iff₀ pn).mpr (b.trans_eq (mul_comm ..))]

theorem mid_compare [NeZero n] {x:Rows n p} (J:Fin k→Fin p)
    {lo mid hi z:ℝ} (hp:0≤hi)
    (ret:∀j,¬omitted (fun i=>x i (J j)) lo mid hi z) (j:Fin k):
    let a:=centeredDesign J x
    let b:=centeredDesign J (middleRows mid x)
    (∑i,|a i j-b i j|)≤2*hi/√n ∧ ∀i,|a i j|≤2*hi/√n ∧ |b i j|≤2*hi/√n:=by
  intro a b
  have u:=retained_mid_residual _ hp (ret j)
  have f:=retained_observation_bound _ (ret j)
  refine ⟨total_displacement (x:=fun i=>x i (J j))
    (y:=fun i=>cut mid (x i (J j))) u,fun i=>⟨centered_max f i,?_⟩⟩
  apply centered_max (x:=fun i=>cut mid (x i (J j)))
  intro l
  unfold cut;split
  · exact f l
  simpa only [abs_zero] using hp

end OrdinaryWildThreeHalves.EvenFit
