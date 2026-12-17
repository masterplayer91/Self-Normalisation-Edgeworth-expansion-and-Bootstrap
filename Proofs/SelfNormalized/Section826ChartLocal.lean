import SelfNormalized.Section826ChartPerturb
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.CubeDensityChart
open SelfNormalized.EmpiricalGaussian (spectrum normalize_matrix standardized)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level radiusCDF_lip)
open scoped Topology ContDiff
variable {R S:Entries p} {κ U η D b ε:ℝ}

theorem Correlation.chart [NeZero p] (cor:Correlation R κ U) (kp:0<κ) (up:0<U)
    (en:0≤ε) (es:ε≤1/2) (small:36*(p:ℝ)*ε≤κ/2)
    (ep:0<η) (hb:b∈Icc η (1-η)) (sy:∀i j,S i j=S j i) (near:‖S-R‖≤ε)
    (j:Fin p) {m:ℕ} (mp:1≤m):
    ContDiffAt ℝ m (widthChart j) (S,b) ∧
    widthChart j (S,b)=movingWidth (Matrix.of S) b j ∧
    η/(16*(p:ℝ))≤widthChart j (S,b):=by
  obtain ⟨floor,sp⟩:=cor.perturb en es small near
  have pos:∀i,0<S i i:=fun i=>lt_of_lt_of_le (by norm_num) (floor i)
  have sym:(scaleScatter (Matrix.of S)).transpose=scaleScatter (Matrix.of S):=by
    ext i l
    simp only [scaleScatter,Matrix.of_apply,Matrix.transpose_apply]
    rw [sy l i,mul_comm]
  let A:=rankFactor (Matrix.of S)
  have fac:A*A.transpose=scaleScatter (Matrix.of S):=
    rankFactor_gram (fun ⟨j,h⟩=>(Real.sqrt_pos.mpr (pos j)).ne' h)
      (SelfNormalized.EmpiricalPrice.ps_of_spectrum _ sym (half_pos kp).le sp)
  have diag(i): (A*A.transpose) i i=1:=by
    rw [fac];simp only [scaleScatter, Matrix.of_apply]
    rw [←sq,sq_sqrt (pos i).le,div_self (pos i).ne']
  have me:ContDiffAt ℝ m (scatterRadius p) (S,b) ∧
      scatterRadius p (S,b)=factorRadius A b:=by
    cases p with
    | zero=>exact Fin.elim0 j
    | succ p=>
      exact scatter_smooth_gaussian p m mp A S pos fac (half_pos kp)
        (by positivity:0<U+κ/2) ep (ep.trans_le hb.1) hb.2 (fac.symm ▸ sp)
  refine ⟨widthChart_smooth j me.1 (pos j),congrArg (fun d=>d*√(S j j)) me.2,?_⟩
  change η/(16*(p:ℝ))≤scatterRadius p (S,b)*√(S j j)
  rw [me.2]
  have bp:=ep.trans_le hb.1
  obtain ⟨_,an,_,ae⟩:=gaussian_cube_level A diag ep (half_pos bp) (by linarith [hb.2])
  obtain ⟨_,bn,_,be⟩:=gaussian_cube_level A diag ep bp hb.2
  have ord:factorRadius A (b/2)≤factorRadius A b:=
    (radiusCDF_le_iff A diag bp (by linarith [hb.2]) an).mp (ae.trans_le (by linarith))
  have t:=radiusCDF_lip A diag (factorRadius A (b/2)) (factorRadius A b)
  rw [be,ae,abs_of_nonneg (by linarith:b-b/2≥0),abs_of_nonneg (sub_nonneg.mpr ord)] at t
  have lower:1/2≤√(S j j):=by
    have q:=sq_sqrt (pos j).le
    nlinarith [sqrt_nonneg (S j j),floor j]
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  apply (div_le_iff₀ (by positivity:0<16*(p:ℝ))).mpr
  nlinarith only [t,hb.1,mul_nonneg pp.le an,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lower bn) pp.le]

#print axioms Correlation.chart

end SelfNormalized.TwoRunBounds
end
