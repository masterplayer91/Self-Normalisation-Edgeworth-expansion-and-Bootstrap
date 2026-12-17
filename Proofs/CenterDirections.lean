import CorrectedFace
open MeasureTheory Set Real Filter Finset
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification GrowingGaussian EmpiricalGaussian OperatorCylinder

def meanTangent {p:ℕ}(S:Entries p)(v:Vec p):Tensor3 p:=fun i j k=>v i*S j k+v j*S i k+v k*S i j
def putMean {p:ℕ}(v:Vec p):Whole p:=((0,0),(v,0))
def putTensor {p:ℕ}(T:Tensor3 p):Whole p:=((0,T),(0,0))
def putEntries {p:ℕ}(T:Entries p):Whole p:=(((T,0),0),(0,0))

theorem mt_bound {p:ℕ}(S:Entries p)(v:Vec p):‖meanTangent S v‖≤3*‖S‖*‖v‖:=by
  have c0:0≤3*‖S‖*‖v‖:=by positivity
  have b(i j k:Fin p):|v i*S j k|≤‖S‖*‖v‖:=by rw [abs_mul,mul_comm];exact mul_le_mul ((norm_le_pi_norm (S j) k).trans (norm_le_pi_norm S j)) (norm_le_pi_norm v i) (abs_nonneg _) (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg c0).2;intro i
  apply (pi_norm_le_iff_of_nonneg c0).2;intro j
  apply (pi_norm_le_iff_of_nonneg c0).2;intro k
  change |v i*S j k+v j*S i k+v k*S i j|≤_
  apply (abs_add_le ..).trans;apply (add_le_add_right (abs_add_le ..) _).trans;linarith only [b i j k,b j i k,b k i j]

theorem mean_center_deriv {p:ℕ}(S:Entries p)(a h:ℝ)(T:Tensor3 p)(v:Vec p):
    HasDerivAt (fun t:ℝ=>centerState (((S,a),T),(t • v,h))) ((0,0),(-h) • meanTangent S v) 0:=by
  have dv(i:Fin p):HasDerivAt (fun t:ℝ=>t*v i) (v i) 0:=by simpa using (hasDerivAt_id (0:ℝ)).mul_const (v i)
  have v2(i j:Fin p):HasDerivAt (fun t:ℝ=>(t*v i)*(t*v j)) 0 0:=by simpa using (dv i).mul (dv j)
  have v3(i j k:Fin p):HasDerivAt (fun t:ℝ=>(2*h)*(t*v i)*(t*v j)*(t*v k)) 0 0:=by
    simpa only [zero_mul,mul_zero,add_zero,mul_assoc] using (((dv i).const_mul (2*h)).mul (dv j) |>.mul (dv k))
  apply HasDerivAt.prodMk
  · apply HasDerivAt.prodMk
    · apply hasDerivAt_pi.2;intro i;apply hasDerivAt_pi.2;intro j
      simpa only [sub_zero] using (hasDerivAt_const (0:ℝ) (S i j)).sub (v2 i j)
    · exact hasDerivAt_const _ _
  · apply hasDerivAt_pi.2;intro i;apply hasDerivAt_pi.2;intro j;apply hasDerivAt_pi.2;intro k
    have l:=(((dv i).mul_const (S j k)).add ((dv j).mul_const (S i k)) |>.add ((dv k).mul_const (S i j))).const_mul h
    have d:=((hasDerivAt_const (0:ℝ) (T i j k)).sub l).add (v3 i j k)
    convert d using 1;dsimp [meanTangent];ring

def fiber_eval {p:ℕ}(double:Bool)(j:Fin p)(S:Entries p)(f:FitState p):ℝ:=
  sqrt (S j j)*(upperScatterRadius f.1+(if double then doubleCubic else quantCubic) f)

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.mean_center_deriv
