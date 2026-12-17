import PhysicalBaselineField
open MeasureTheory Real Set Filter Finset Function Matrix
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
set_option maxHeartbeats 1000000
set_option maxRecDepth 2000

theorem pure_tensor_congr {p}(d:ℕ){f g:E→ℝ}(L:Vec p→L[ℝ]E){z:E}(eq:f=ᶠ[𝓝 z]g)(a:Slots p d):
  pureTensor d f L z a=pureTensor d g L z a:=by
  have h:f=ᶠ[𝓝[Set.univ] z]g:=by simpa using eq
  have j:iteratedFDeriv ℝ d f z=iteratedFDeriv ℝ d g z:=by
    simpa only [iteratedFDerivWithin_univ] using h.iteratedFDerivWithin_eq (𝕜:=ℝ) eq.eq_of_nhds d
  simp only [pureTensor,j]

theorem mixed_ray_tensor_local {p}(i j:ℕ)(f:E→ℝ)(L N:Vec p→L[ℝ]E)(z:E)(sm:ContDiffAt ℝ (i+j:ℕ) f z)(x y:Vec p):
    rowCoefficient i j (fun u=>f (z+u.1 • L x+u.2 • N y))=
      ∑a:Slots p i,∑b:Slots p j,mixedTensor i j f L N z a b*mark i x a*mark j y b:=by
  obtain ⟨g,gs,eq⟩:=global_germ sm
  have s:Continuous (fun u:RowPlane=>z+u.1 • L x+u.2 • N y):=(continuous_const.add (continuous_fst.smul continuous_const)).add (continuous_snd.smul continuous_const)
  have tend:Tendsto (fun u:RowPlane=>z+u.1 • L x+u.2 • N y) (𝓝 0) (𝓝 z):=by simpa using s.continuousAt (x:=(0:RowPlane)) |>.tendsto
  have localEq:(fun u:RowPlane=>g (z+u.1 • L x+u.2 • N y))=ᶠ[𝓝 0](fun u=>f (z+u.1 • L x+u.2 • N y)):=tend.eventually eq
  rw [←coefficient_congr i j localEq,mixed_ray_tensor i j g L N z gs x y]
  apply sum_congr rfl;intro a _
  apply sum_congr rfl;intro b _
  have t:(fun z=>pureTensor j g N z b)=ᶠ[𝓝 z](fun z=>pureTensor j f N z b):=eq.eventually_nhds.mono (fun v h=>pure_tensor_congr j N h b)
  rw [mixedTensor,mixedTensor,pure_tensor_congr i L t a]

def genuineOmission {p}(j C:ℝ)(q:Entries p×ℝ→ℝ)(e:Nuisance p)(x y:Vec p)(w:RowPlane):ℝ:=
  referenceOrdinate j e.1 e.2.1 q e.2.2 C 0 0 0 (((0,(chosenRow e.1 x 0 true,chosenRow e.1 y 0 true)),w.1),w.2)

def bFourth {p}(q:Entries p×ℝ→ℝ)(e:Nuisance p):Tensor p 4:=pureTensor 4 (bField q) (bLeft p) (bAnchor e)
def bDouble {p}(q:Entries p×ℝ→ℝ)(e:Nuisance p):Slots p 3→Slots p 3→ℝ:=mixedTensor 3 3 (bField q) (bLeft p) (bRight p) (bAnchor e)

theorem bFour_smooth {p}(r:ℕ)(q:Entries p×ℝ→ℝ)(e:Nuisance p)(dg:∀i,e.1 i i=1)
    (det:0<Matrix.det e.2.1)(qs:ContDiffAt ℝ (r+4:ℕ) q (e.1,e.2.2))(j:Slots p 4):
    ContDiffAt ℝ r (fun t=>bFourth q t j) e:=by
  have c:ContDiff ℝ r (bAnchor (p:=p)):=contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)
  exact (pure_tensor_smooth 4 r (bField q) (bLeft p) (bAnchor e) (bfield_smooth _ q e dg det qs) j).comp e c.contDiffAt

theorem bDouble_smooth {p}(r:ℕ)(q:Entries p×ℝ→ℝ)(e:Nuisance p)(dg:∀i,e.1 i i=1)
    (det:0<Matrix.det e.2.1)(qs:ContDiffAt ℝ (r+3+3:ℕ) q (e.1,e.2.2))(i j:Slots p 3):
    ContDiffAt ℝ r (fun t=>bDouble q t i j) e:=by
  have c:ContDiff ℝ r (bAnchor (p:=p)):=contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)
  exact (mixed_tensor_smooth 3 3 r (bField q) (bLeft p) (bRight p) (bAnchor e) (bfield_smooth _ q e dg det qs) i j).comp e c.contDiffAt

theorem genuine_wave_terms {p}(j C:ℝ)(q:Entries p×ℝ→ℝ)(e:Nuisance p)(x y:Vec p)
    (dg:∀i,e.1 i i=1)(det:0<Matrix.det e.2.1)(qs:ContDiffAt ℝ 6 q (e.1,e.2.2))
    (pos:0<q (e.1,e.2.2))(cap:q (e.1,e.2.2)<C):
    rowCoefficient 4 0 (genuineOmission j C q e x y)=lin (bFourth q e) (mark 4 x) ∧
    rowCoefficient 3 3 (genuineOmission j C q e x y)=bil (bDouble q e) (mark 3 x) (mark 3 y):=by
  have h:=baseline_two_real_germ j C q e x y qs.continuousAt pos cap
  have sm:=bfield_smooth 6 q e dg det qs
  constructor
  · refine (coefficient_congr 4 0 h).trans ?_
    simp only [rowCoefficient,partialY,iteratedDeriv_zero,zero_smul,add_zero,Nat.factorial_zero,Nat.cast_one,mul_one]
    exact ray_tensor_local 4 _ _ _ (sm.of_le (by decide)) x
  · refine (coefficient_congr 3 3 h).trans ?_
    exact mixed_ray_tensor_local 3 3 _ _ _ _ sm x y

theorem integrated_genuine_waves {p}[NeZero p](P:RowLaw p){M:ℝ}(mom:momentBound P 6 M)(j C:ℝ)
    (q:Entries p×ℝ→ℝ)(e:Nuisance p)(dg:∀i,e.1 i i=1)(det:0<Matrix.det e.2.1)
    (qs:ContDiffAt ℝ 6 q (e.1,e.2.2))(pos:0<q (e.1,e.2.2))(cap:q (e.1,e.2.2)<C):
    (∫x,rowCoefficient 4 0 (genuineOmission j C q e x 0) ∂(P:Measure (Vec p)))=lin (bFourth q e) (moment P 4) ∧
    (∫v:Vec p×Vec p,rowCoefficient 3 3 (genuineOmission j C q e v.1 v.2) ∂(P:Measure (Vec p)).prod P)=
      bil (bDouble q e) (moment P 3) (moment P 3):=by
  constructor
  · simp_rw [(genuine_wave_terms j C q e _ _ dg det qs pos cap).1];apply fourth_contract P mom
  · simp_rw [(genuine_wave_terms j C q e _ _ dg det qs pos cap).2];apply cubic_contract P mom
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.integrated_genuine_waves
#print axioms SelfNormalized.CubeDensityChart.bDouble_smooth
