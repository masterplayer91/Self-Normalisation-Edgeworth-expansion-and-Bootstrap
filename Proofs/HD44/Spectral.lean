import HD44.PairBound
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace GaussianPair
variable {x : Rows n p} {j k' : Fin p}

theorem corr_symm (P : RowLaw p) (i j : Fin p) : correl P i j = correl P j i := by
  unfold correl;apply integral_congr_ae
  exact ae_of_all _ fun _ => mul_comm _ _

theorem row_energy (std : standardRows P) (law : spectralBounds P κ K)
    (kn : 0 ≤ κ) (kp : 0 < K) (j : Fin p) :
    ∑ i, correl P j i^2 ≤ K := by
  let v := fun i => correl P j i
  let z := fun i => (if i=j then K else 0)-v i
  have q := (mul_nonneg kn (sum_nonneg (s:=univ) fun i _ => sq_nonneg (z i))).trans (law z).1
  have f (i : Fin p) :
      (∑ l, z i * correl P i l * z l) =
        z i * v i * K - ∑ l, z i * correl P i l * v l := by
    simp only [z,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
    rw [corr_symm P i j]
  have r : ∑ i,z i*v i*K = K^2 - K*∑ i, v i ^2 := by
    simp only [z,sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,
      ←sum_mul,←sq]
    rw [show v j = 1 from (std j).2];ring
  have t : (∑ i,∑ l,z i*correl P i l*v l) =
      K*(∑ i,v i^2) - ∑ i,∑ l,v i*correl P i l*v l := by
    simp only [z,sub_mul,sum_sub_distrib]
    congr 1
    rw [sum_comm,mul_sum]
    apply sum_congr rfl;intro i _
    simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,v];ring
  simp_rw [f] at q
  rw [sum_sub_distrib,r,t] at q
  apply le_of_mul_le_mul_left _ kp
  change K*(∑ i,v i^2) ≤ K*K
  linarith only [q,(law v).2]

open Mill
variable [NeZero n] [NeZero p]

theorem norm_lower (std : standardRows P) (g : closeGram P M B x)
    (small : widthGram n p M B ≤ 1/2) (j : Fin p) :
    √((n:ℝ)/2) ≤ columnNorm x j := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have b := ((le_mul_of_one_le_left (abs_nonneg _) size_lb).trans (g j j)).trans small
  rw [(std j).2,abs_le] at b
  have u : (1:ℝ)/2 ≤ gram x j j / n := by linarith
  apply Real.sqrt_le_sqrt
  simpa only [gram,←sq] using (show (n:ℝ)/2 ≤ gram x j j from by
    linarith only [(le_div_iff₀ np).mp u])

theorem bias (std : standardRows P) (g : closeGram P M B x) (small : widthGram n p M B ≤ 1/2)
    (loc : s^2 ≤ T*Dsize n p) (tn : 0 ≤ T) (e : T*widthGram n p M B ≤ δ/4) (j k : Fin p) :
    |rij x j k| *s^2 ≤ 2*|correl P j k| *s^2 + δ/2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have q := mul_le_mul (norm_lower std g small j) (norm_lower std g small k)
    (Real.sqrt_nonneg _) (show 0 ≤ columnNorm x j by unfold columnNorm; positivity)
  rw [Real.mul_self_sqrt (by positivity)] at q
  have d := lt_of_lt_of_le (by positivity) q
  have f : |rij x j k| ≤ 2*|gram x j k / n| := by
    have v : rij x j k = gram x j k / (columnNorm x j * columnNorm x k) := by
      simp only [rij,gram,prj,div_mul_div_comm,←sum_div]
    rw [v,abs_div,abs_of_pos d,abs_div,abs_of_pos np,div_le_iff₀ d]
    have h := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 2*(|gram x j k|/n))
    exact le_trans (le_of_eq (by field_simp <;> ring)) h
  have z := mul_le_mul_of_nonneg_left (g j k) tn
  have h := mul_le_mul_of_nonneg_right loc (abs_nonneg (gram x j k/n-correl P j k))
  have u := abs_sub_abs_le_abs_sub (gram x j k/n) (correl P j k)
  linarith only [mul_le_mul_of_nonneg_right f (sq_nonneg s),
    mul_le_mul_of_nonneg_right u (sq_nonneg s),z,h,e]

end GaussianPair
end HD44.Six
