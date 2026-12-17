import PackedBranchShape
open Real Set MeasureTheory Finset Matrix Filter
open scoped BigOperators Classical Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalOrdinary CubeTensorMoments EmpiricalGaussian EmpiricalCube EmpiricalReservoir EmpiricalCalibration GaussianReference BootstrapInterpolation
open PolynomialBandShift (Frame)
set_option maxHeartbeats 800000
set_option maxRecDepth 1700

def branchConstant {p k:ℕ}(F:Frame p k 4):ℝ:=1+sqrt k+‖lowPut F‖*p
def branchWeight {p k:ℕ}(F:Frame p k 4)(z:Vec p×Vec p):ℝ:=branchConstant F*productEnvelope z

theorem branch_constant_one {p k:ℕ}(F:Frame p k 4):1≤branchConstant F:=by
  unfold branchConstant;linarith only [sqrt_nonneg (k:ℝ),mul_nonneg (norm_nonneg (lowPut F)) (Nat.cast_nonneg p)]

theorem branch_weight_one {p k:ℕ}(F:Frame p k 4)(z:Vec p×Vec p):1≤branchWeight F z:=
  one_le_mul_of_one_le_of_one_le (branch_constant_one F) (product_envelope_one z)

theorem branch_degree_bound {p k:ℕ}(F:Frame p k 4)(A:Mat p)(dg:∀i,(A*A.transpose) i i=1)(z:Vec p×Vec p)(b:Bool)(i:Fin 4):
    ‖branchShape F (A*A.transpose) z.1 (A.mulVec z.2) b i‖≤(branchWeight F z)^(i.val+1):=by
  let C:=branchConstant F;let w:=productEnvelope z;let W:=branchWeight F z
  have c1:1≤C:=branch_constant_one F
  have w1:1≤w:=product_envelope_one z
  have W1:1≤W:=branch_weight_one F z
  have sk:sqrt k≤C:=by dsimp [C,branchConstant];linarith only [mul_nonneg (norm_nonneg (lowPut F)) (Nat.cast_nonneg p)]
  have op:‖lowPut F‖*p≤C:=by dsimp [C,branchConstant];linarith only [sqrt_nonneg (k:ℝ)]
  have xx:‖z.1‖≤w:=by dsimp [w,productEnvelope];linarith only [norm_nonneg z.2]
  have zz:‖z.2‖≤w:=by dsimp [w,productEnvelope];linarith only [norm_nonneg z.1]
  cases b
  · have gb:=gram_bounds A dg
    have sq:‖packedScatter F (A*A.transpose)‖≤sqrt k:=by
      apply (sup_bounds _).2.trans
      apply le_trans _ (mul_one (sqrt k)).le
      apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
      apply (pi_norm_le_iff_of_nonneg zero_le_one).2;intro j
      change |if h:j∈Set.range (quadSlot F) then _ else 0|≤1
      split_ifs with h
      · exact gb.2.1 ..
      · norm_num
    fin_cases i
    · change ‖lowPut F (A.mulVec z.2)‖≤W^(0+1)
      have lb:‖lowPut F (A.mulVec z.2)‖≤‖lowPut F‖*((p:ℝ)*‖z.2‖):=((lowPut F).le_opNorm _).trans (mul_le_mul_of_nonneg_left (gb.2.2 _) (norm_nonneg _))
      simpa only [Nat.zero_add,pow_one,mul_assoc,W,branchWeight,C,w] using lb.trans ((mul_assoc ..).symm.le.trans (mul_le_mul op zz (norm_nonneg _) (zero_le_one.trans c1)))
    · change ‖packedScatter F (A*A.transpose)‖≤W^2
      exact sq.trans (sk.trans ((le_mul_of_one_le_right (zero_le_one.trans c1) w1).trans (by simpa using pow_le_pow_right₀ W1 (by decide:1≤2))))
    · change ‖(0:EV k)‖≤W^3;rw [norm_zero];positivity
    · change ‖(0:EV k)‖≤W^4;rw [norm_zero];positivity
  · change ‖part F (i.val+1) 1 z.1‖≤W^(i.val+1)
    have c: sqrt k≤C^(i.val+1):=sk.trans (by simpa only [pow_one] using (pow_le_pow_right₀ c1 (show (1:ℕ) ≤ i.val+1 by omega)))
    calc
      _≤sqrt k*‖z.1‖^(i.val+1):=by simpa only [one_mul] using part_radius F (i.val+1) (by norm_num:0≤(1:ℝ)) z.1
      _≤C^(i.val+1)*w^(i.val+1):=mul_le_mul c (pow_le_pow_left₀ (norm_nonneg _) xx _) (by positivity) (by positivity)
      _=W^(i.val+1):=(mul_pow C w (i.val+1)).symm

def normalizedBranch {p k:ℕ}(F:Frame p k 4)(A:Mat p)(z:Vec p×Vec p)(b:Bool):RowShape (EV k):=
  fun i=>((branchWeight F z)^(i.val+1))⁻¹ • branchShape F (A*A.transpose) z.1 (A.mulVec z.2) b i

theorem normalized_branch_unit {p k:ℕ}(F:Frame p k 4)(A:Mat p)(dg:∀i,(A*A.transpose) i i=1)(z:Vec p×Vec p)(b:Bool):
    ‖normalizedBranch F A z b‖≤1:=by
  have p:0<branchWeight F z:=zero_lt_one.trans_le (branch_weight_one F z)
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2;intro i
  rw [normalizedBranch,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 (pow_pos p _))]
  simpa only [inv_mul_cancel₀ (pow_ne_zero _ p.ne')] using
    mul_le_mul_of_nonneg_left (branch_degree_bound F A dg z b i) (inv_nonneg.mpr (pow_nonneg p.le (i.val+1)))

theorem weighted_shape_degree {p k:ℕ}(F:Frame p k 4)(A:Mat p)(z:Vec p×Vec p)(b:Bool)(i:Fin 4)(t:ℝ):
    t^(i.val+1) • branchShape F (A*A.transpose) z.1 (A.mulVec z.2) b i=
    (t*branchWeight F z)^(i.val+1) • normalizedBranch F A z b i:=by
  have nz:branchWeight F z≠0:=(zero_lt_one.trans_le (branch_weight_one F z)).ne'
  unfold normalizedBranch
  simp only [mul_pow,smul_smul,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ nz),mul_one]

theorem weighted_branch_curve {p k:ℕ}(F:Frame p k 4)(A:Mat p)(z:Vec p×Vec p)(b:Bool)(t:ℝ):
    packedBranch F (A*A.transpose) t z.1 (A.mulVec z.2) b=
      rowCurve (normalizedBranch F A z b) (t*branchWeight F z):=by
  rw [packed_branch_curve];unfold rowCurve;exact Finset.sum_congr rfl (fun i _=>weighted_shape_degree F A z b i t)

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.weighted_branch_curve
