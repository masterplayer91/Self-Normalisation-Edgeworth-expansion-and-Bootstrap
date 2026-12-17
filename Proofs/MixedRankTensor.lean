import BaselineJetTensors
open MeasureTheory Real Set Filter Finset Function
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
/-- Evaluate the two-row Taylor coefficient by basis expansion of the two
real rows separately. The coefficients are local derivatives of the reference
probability in its geometric inputs. -/
theorem mixed_ray_tensor {p}(i j:ℕ)(f:E→ℝ)(L N:Vec p→L[ℝ]E)(z:E)(sm:ContDiff ℝ (i+j:ℕ) f)(x y:Vec p):
    rowCoefficient i j (fun u=>f (z+u.1 • L x+u.2 • N y))=
      ∑a:Slots p i,∑b:Slots p j,mixedTensor i j f L N z a b*mark i x a*mark j y b:=by
  classical
  let g:=fun (b:Slots p j) t=>pureTensor j f N t b
  let W:=fun t:E=>∑b:Slots p j,(mark j y b) • (g b t)
  have sg(b):ContDiff ℝ i (g b):=contDiff_iff_contDiffAt.mpr (fun t=>pure_tensor_smooth j i f N t sm.contDiffAt b)
  have sw:ContDiff ℝ i W:=ContDiff.sum (fun b _=>(sg b).const_smul _)
  have iq:(j.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero j
  have ia:(i.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero i
  have val(t:ℝ):partialY j (fun u=>f (z+u.1 • L x+u.2 • N y)) (t,0)=(j.factorial:ℝ)*W (z+t • L x):=by
    have v:=ray_tensor_local j f N (z+t • L x) ((sm.of_le (by exact_mod_cast (show j ≤ i + j from Nat.le_add_left j i))).contDiffAt) y
    have e:=((div_eq_iff iq).mp v)
    unfold partialY;dsimp only
    have wl:CubeTensorMoments.lin (pureTensor j f N (z+t • L x)) (mark j y)=W (z+t • L x):=by
      unfold CubeTensorMoments.lin W g
      apply sum_congr rfl;intro b _;exact mul_comm ..
    rw [e,wl,mul_comm]
  have ex:iteratedDeriv i (fun t:ℝ=>W (z+t • L x)) 0/(i.factorial:ℝ)=CubeTensorMoments.lin (pureTensor i W L z) (mark i x):=
    ray_tensor_local i W L z sw.contDiffAt x
  have nw:ContDiff ℝ i (fun t:ℝ=>W (z+t • L x)):=sw.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  unfold rowCoefficient;simp_rw [val];rw [iteratedDeriv_const_mul nw.contDiffAt]
  rw [show (j.factorial:ℝ)*iteratedDeriv i (fun t:ℝ=>W (z+t • L x)) 0/((i.factorial:ℝ)*(j.factorial:ℝ))=
      iteratedDeriv i (fun t:ℝ=>W (z+t • L x)) 0/(i.factorial:ℝ) by field_simp;ring,ex]
  unfold CubeTensorMoments.lin
  apply sum_congr rfl;intro a _
  have e:=congrFun (iteratedFDeriv_sum (u:=univ) (f:=fun (b:Slots p j) t=>(mark j y b) • g b t) (fun b _=>(sg b).const_smul _)) z
  have it:iteratedFDeriv ℝ i W z=∑b:Slots p j,mark j y b • (iteratedFDeriv ℝ i (g b) z):=by
    rw [e];simp only [sum_apply]
    apply sum_congr rfl;intro b _
    exact iteratedFDeriv_const_smul_apply' (sg b).contDiffAt
  change (iteratedFDeriv ℝ i W z (fun t=>L (basisRow (a t)))/(i.factorial:ℝ))*(mark i x a)=_
  rw [it,ContinuousMultilinearMap.sum_apply,Finset.sum_div,Finset.sum_mul]
  apply sum_congr rfl;intro b _
  change ((mark j y b)*iteratedFDeriv ℝ i (g b) z (fun t=>L (basisRow (a t)))/(i.factorial:ℝ))*(mark i x a)=
    (iteratedFDeriv ℝ i (g b) z (fun t=>L (basisRow (a t)))/(i.factorial:ℝ))*(mark i x a)*(mark j y b)
  ring
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.mixed_ray_tensor
