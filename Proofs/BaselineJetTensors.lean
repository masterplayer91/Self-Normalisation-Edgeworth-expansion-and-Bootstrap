import PackedClassWidth
import ParentSignedCalibration
open MeasureTheory Real Set Filter Finset Function
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]

def basisRow {p:ℕ}(j:Fin p):Vec p:=Pi.single j 1

theorem vec_coordinate_sum {p:ℕ}(x:Vec p):
    x=∑j:Fin p,x j • basisRow j:=by
  classical
  funext i;rw [Finset.sum_apply]
  simp [basisRow,Pi.single_apply]

/-- Evaluate a spatial jet on a row repeated d times without an abstract tensor
product. Slots may coincide and their multiplicities are retained. -/
theorem diagonal_slot_tensor {p d:ℕ}(L:Vec p→L[ℝ]E)(A:E [×d]→L[ℝ]ℝ)(x:Vec p):
    A (fun _=>L x)=∑j:Slots p d, (mark d x j)*A (fun i=>L (basisRow (j i))):=by
  classical
  have ex:L x=∑j:Fin p,x j • L (basisRow j):=calc
    _=L (∑j:Fin p,x j • basisRow j):=congrArg L (vec_coordinate_sum x)
    _=_:=by simp
  conv_lhs=>rw [ex]
  change A.toMultilinearMap (fun _=>∑j:Fin p,x j • L (basisRow j))=_
  rw [A.toMultilinearMap.map_sum (fun (_:Fin d)(j:Fin p)=>x j • L (basisRow j))]
  apply sum_congr rfl;intro j _
  exact A.toMultilinearMap.map_smul_univ (fun t=>x (j t)) (fun t=>L (basisRow (j t)))

/-- Ordinary derivative along an affine ray, including the factorial order
zero convention. -/
theorem scalar_ray_jet (d:ℕ)(f:E→ℝ)(z v:E)(sm:ContDiff ℝ d f):
    iteratedDeriv d (fun t:ℝ=>f (z+t • v)) 0=iteratedFDeriv ℝ d f z (fun _=>v):=by
  let B:ℝ→L[ℝ]E:=(ContinuousLinearMap.id ℝ ℝ).smulRight v
  let g:=fun y:E=>f (z+y)
  have gd:ContDiff ℝ d g:=sm.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv d (g ∘ B) 0=_
  rw [iteratedDeriv_eq_iteratedFDeriv,B.iteratedFDeriv_comp_right gd _ le_rfl]
  simp only [map_zero,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ d (fun y=>f (z+y)) 0 (fun _=> (1:ℝ) • v)=_
  rw [iteratedFDeriv_comp_add_left];simp

def pureTensor {p}(d:ℕ)(f:E→ℝ)(L:Vec p→L[ℝ]E)(z:E):Tensor p d:=fun j=>
  iteratedFDeriv ℝ d f z (fun i=>L (basisRow (j i)))/(d.factorial:ℝ)
theorem pure_tensor_smooth {p}(d r:ℕ)(f:E→ℝ)(L:Vec p→L[ℝ]E)(z:E)
    (s:ContDiffAt ℝ (r+d:ℕ) f z)(j:Slots p d):
    ContDiffAt ℝ r (fun z=>pureTensor d f L z j) z:=by
  have sm:=s.iteratedFDeriv_right (i:=d) (m:=r) (by simp)
  let ev:=ContinuousMultilinearMap.apply ℝ (fun _:Fin d=>E) ℝ (fun i=>L (basisRow (j i)))
  exact (ev.contDiff.contDiffAt.comp z sm).div_const _

theorem ray_tensor_local {p}(d:ℕ)(f:E→ℝ)(L:Vec p→L[ℝ]E)(z:E)(s:ContDiffAt ℝ d f z)(x:Vec p):
    iteratedDeriv d (fun t:ℝ=>f (z+t • L x)) 0/(d.factorial:ℝ)=CubeTensorMoments.lin (pureTensor d f L z) (mark d x):=by
  obtain ⟨g,gs,gf⟩:=global_germ s
  have tc:Continuous (fun t:ℝ=>z+t • L x):=continuous_const.add (continuous_id.smul continuous_const)
  have t:Tendsto (fun t:ℝ=>z+t • L x) (𝓝 0) (𝓝 z):=by simpa using tc.continuousAt (x:=(0:ℝ)) |>.tendsto
  have loc:(fun t:ℝ=>g (z+t • L x))=ᶠ[𝓝 0](fun t:ℝ=>f (z+t • L x)):=t.eventually gf
  have v:=loc.iteratedDeriv_eq d
  change iteratedDeriv d (fun t:ℝ=>g (z+t • L x)) 0=iteratedDeriv d (fun t:ℝ=>f (z+t • L x)) 0 at v
  have gd:iteratedFDeriv ℝ d g z=iteratedFDeriv ℝ d f z:=by
    have ev:g=ᶠ[𝓝[Set.univ] z]f:=by simpa using gf
    simpa only [iteratedFDerivWithin_univ] using ev.iteratedFDerivWithin_eq (𝕜:=ℝ) gf.eq_of_nhds d
  rw [←v,scalar_ray_jet d g z _ gs,gd,diagonal_slot_tensor L _ x]
  unfold CubeTensorMoments.lin pureTensor;rw [Finset.sum_div]
  apply sum_congr rfl;intro j _;ring

/-- The coefficient of two real inserted rows is bilinear in their cubic
moment tensors. The smooth scalar field includes the actual moving cutoff. -/
def mixedTensor {p}(i j:ℕ)(f:E→ℝ)(L N:Vec p→L[ℝ]E)(z:E)(u:Slots p i)(v:Slots p j):ℝ:=
  pureTensor i (fun b=>pureTensor j f N b v) L z u

theorem mixed_tensor_smooth {p}(i j r:ℕ)(f:E→ℝ)(L N:Vec p→L[ℝ]E)(z:E)
    (s:ContDiffAt ℝ (r+i+j:ℕ) f z)(u:Slots p i)(v:Slots p j):
    ContDiffAt ℝ r (fun z=>mixedTensor i j f L N z u v) z:=
  pure_tensor_smooth i r _ L z (pure_tensor_smooth j (r+i) f N z s v) u

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.ray_tensor_local
#print axioms SelfNormalized.CubeDensityChart.mixed_tensor_smooth
