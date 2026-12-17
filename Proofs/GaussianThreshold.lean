import PriceCurve
import QuantileSlope
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators Matrix Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open GrowingGaussian Specification EmpiricalGaussian OperatorCylinder

def thresholdDensity {p:ℕ}(A:M p)(z:ℝ):ℝ:=-(∑i,ddWord (factorBox A (fun _=>Iic z)) [i] 0)
def covBoundary {p:ℕ}(A H:M p)(z:ℝ):ℝ:=(∑i,∑j,H i j*ddWord (factorBox A (fun _=>Iic z)) [i,j] 0)/2

theorem threshold_curve {p:ℕ}(D:ℝ→M (p+1))(H:M (p+1))(sym:H.transpose=H)
    {κ K:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram (D 0)) κ K)
    (dh:∀i j,HasDerivAt (fun t=>gram (D t) i j) (H i j) 0)(z c:ℝ):
    HasDerivAt (fun t=>diagonalCdf (D t) false (z+t*c))
      (c*thresholdDensity (D 0) z+covBoundary (D 0) H z) 0:=by
  have ee(t:ℝ):diagonalCdf (D t) false (z+t*c)=factorBox (D t) (fun _=>Iic z) (0+t • (fun _=>-c)):=by
    rw [threshold_as_box];congr 1;ext i;simp
  simp_rw [ee]
  have q:=price_covariance_curve D H sym kp Kp sp dh (fun _=>Iic z) (fun _=>measurableSet_Iic) 0 (fun _=>-c)
  convert q using 1
  simp only [thresholdDensity,covBoundary,neg_mul,Finset.sum_neg_distrib,Finset.mul_sum,mul_neg]

theorem density_positive {p:ℕ}(A:M (p+1)){κ K:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram A) κ K)(z:ℝ):
    0<thresholdDensity A z:=by
  have d:=threshold_curve (fun _=>A) 0 (by simp) kp Kp sp (fun i j=>by simpa using hasDerivAt_const (0:ℝ) (gram A i j)) z 1
  simp only [covBoundary,Matrix.zero_apply,zero_mul,Finset.sum_const_zero,zero_div,one_mul,add_zero,mul_one] at d
  obtain ⟨c,cp,sl⟩:=one_slope A kp Kp sp z (z+1)
  apply cp.trans_le
  apply ge_of_tendsto (x:=𝓝[>] (0:ℝ)) d.tendsto_slope_zero_right
  have e:∀ᶠt in 𝓝[>] (0:ℝ),t<1:=mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,e] with t ht ht1
  have pt:0<t:=ht
  have q:=sl z ⟨le_rfl,by linarith⟩ (z+t) ⟨by linarith,by linarith⟩ (by linarith)
  simp only [zero_add,add_zero,smul_eq_mul]
  rw [←div_eq_inv_mul,le_div_iff₀ pt];linarith

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.density_positive
