import SignedGaussianSubface
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Specification Experiments CubeDensityChart ShiftedInversion

def marker {p Ω}(X:Ω→V p)(S:Entries p)(x:Ω):FaceSpace p:=squarePart (markRows X S x)

theorem marker_meas {p Ω}[MeasurableSpace Ω](X:Ω→V p)(xm:Measurable X)(S:Entries p):
    Measurable (marker X S):=by
  have mp:Measurable (@squarePart p):=by unfold squarePart unpackMat;fun_prop
  exact mp.comp (rawMark_meas X S xm)

theorem marker_bound {p Ω}(X:Ω→V p)(S:Entries p)(r:Ω→ℝ)(x:Ω)(rp:1≤r x)(xr:‖X x‖≤r x)
    {K:ℝ}(Sp:0≤K)(Sb:‖S‖≤K):‖marker X S x‖≤(1+K)*(r x)^2:=by
  have entry(i j:Fin p):‖X x i*X x j-S i j‖≤(1+K)*(r x)^2:=by
    have m:=norm_sub_le (X x i*X x j) (S i j)
    rw [norm_mul] at m
    have xy:=mul_le_mul ((norm_le_pi_norm (X x) i).trans xr) ((norm_le_pi_norm (X x) j).trans xr) (norm_nonneg _) (by linarith)
    have ss:=((norm_le_pi_norm (S i) j).trans ((norm_le_pi_norm S i).trans Sb))
    nlinarith only [m,xy,ss,mul_le_mul_of_nonneg_left (show 1≤(r x)^2 by nlinarith only [rp,sq_nonneg (r x-1)]) Sp]
  have normM: ‖unpackMat (markRows X S x)‖≤(1+K)*(r x)^2:=(pi_norm_le_iff_of_nonneg (by positivity)).2
    (fun i=>(pi_norm_le_iff_of_nonneg (by positivity)).2 (fun j=>by simpa [unpackMat,markRows] using entry i j))
  simpa [marker,squarePart,Prod.norm_def] using normM

theorem marker_mean {p Ω}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→V p)(xm:Measurable X)
    (S:Entries p)(x4:∀i,MemLp (fun x=>X x i) 4 μ)(ex:∀i,∫x,X x i ∂μ=0)
    (es:∀i j,∫x,X x i*X x j ∂μ=S i j)(L:FaceSpace p→L[ℝ]ℝ):
    Integrable (fun x=>L (marker X S x)) μ ∧ ∫x,L (marker X S x) ∂μ=0:=by
  obtain ⟨yi,yc⟩:=squareMark_i μ X S xm x4 ex es
  have ident(x:Ω):L (marker X S x)=∑i,∑j,L (matrixUnit i j)*markRows X S x (slot p (.inl (i,j))):=matrix_coordinates L _
  have ii(i j:Fin p):Integrable (fun x=>L (matrixUnit i j)*markRows X S x (slot p (.inl (i,j)))) μ:=
    ((yi _).integrable (by norm_num)).const_mul _
  have row(i:Fin p):Integrable (fun x=>∑j,L (matrixUnit i j)*markRows X S x (slot p (.inl (i,j)))) μ:=integrable_finset_sum _ (fun j _=>ii i j)
  simp_rw [ident]
  refine ⟨integrable_finset_sum _ (fun i _=>row i),?_⟩
  rw [integral_finset_sum _ (fun i _=>row i)]
  apply sum_eq_zero;intro i _
  rw [integral_finset_sum _ (fun j _=>ii i j)]
  simp only [integral_const_mul,yc,mul_zero,sum_const_zero]

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.marker_mean
