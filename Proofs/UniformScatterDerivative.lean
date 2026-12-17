import FitScatterDirections
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification GrowingGaussian EmpiricalGaussian OperatorCylinder

/-- Quantitative form of L₂=L₂,₀+O(‖W‖) for the actual corrected face.
The base state has W=h m₃, so C‖W‖ is the required h‖m₃‖.
The statement allows arbitrary raw cubic tensor and scatter displacement. -/
theorem uniform_scatter_derivative (p:ℕ){κ K η B W H:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2)(b:Bool)(j:Fin (p+1)):
  ∃C:ℝ,0≤C ∧ ∀{S:Entries (p+1)}{a h:ℝ}{T:Tensor3 (p+1)},
    let q:Whole (p+1):=(((S,a),T),(0,h))
    q∈faceCenters (p+1) κ K η B W H → ∀E:Entries (p+1),
       |(fderiv ℝ (correctedFace b j) q) (putEntries E)-(fderiv ℝ (fittedThreshold j) (S,a)) (E,0)|≤C*‖T‖*‖E‖:=by
  let K':=faceCenters (p+1) κ K η B W H;let F:=correctedFace b j
  have hc:IsCompact K':=((spectralClass_compact ..).prod (isCompact_closedBall _ _)).prod (isCompact_singleton.prod isCompact_Icc)
  obtain ⟨C,c0,cb⟩:=grad_fiber_bound F K' hc (corrected_base_regular p 2 kp Kp ep eu b j)
  refine ⟨C,c0,?_⟩
  intro S a h T q hq E
  let z:Whole (p+1):=(((S,a),0),(0,h))
  let V:Set (Whole (p+1)):=(({(S,a)}:Set (Entries (p+1)×ℝ)) ×ˢ closedBall (0:Tensor3 (p+1)) W) ×ˢ {((0:Vec (p+1)),h)}
  have vn:Convex ℝ V:=((convex_singleton _).prod (convex_closedBall _ _)).prod (convex_singleton _)
  have subset:V⊆K':=by
    rintro ⟨⟨s,u⟩,p'⟩ ⟨⟨hs,hu⟩,hp⟩;obtain rfl:s=(S,a):=hs;obtain rfl:p'=((0:Vec (p+1)),h):=hp
    exact ⟨⟨hq.1.1,hu⟩,hq.2⟩
  have qmem:q∈V:=⟨⟨rfl,hq.1.2⟩,rfl⟩
  have zw:0≤W:=(dist_nonneg : 0≤dist T 0).trans hq.1.2
  have zmem:z∈V:=⟨⟨rfl,mem_closedBall_self zw⟩,rfl⟩
  have ja:=cb V vn subset z zmem q qmem
  have diff:‖q-z‖=‖T‖:=by simp [q,z,Prod.norm_def]
  rw [diff] at ja
  obtain ⟨_,ha,sy,dg,sp⟩:=hq.1.1
  change ∀i,S i i=1 at dg
  let R:=Matrix.of S;let A:=factorOf R
  have g:gram A=R:=gram_factorOf R (ps_of_spectrum R (Matrix.ext (fun k l=>sy l k)) kp.le sp)
  have d(i):0<S i i:=by rw [dg];norm_num
  have co:gram A=Matrix.of (CubeDensityChart.corrEntries S):=by rw [g];ext i k;change S i k=S i k/(sqrt (S i i)*sqrt (S k k));simp [dg]
  have rank:=(scatterRadius_smooth 1 le_rfl A S d co kp Kp (by rw [g];exact sp) ep eu ha).1
  have vv:ContDiffAt ℝ 1 (fun s:Entries (p+1)×ℝ=>s.1 j j) (S,a):=(((contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Vec (p+1)) j)).comp contDiff_fst).contDiffAt
  have ds:DifferentiableAt ℝ (fittedThreshold j) (S,a):=((vv.sqrt (d j).ne').mul rank).differentiableAt le_rfl
  have dz:DifferentiableAt ℝ F z:=(corrected_base_regular p 1 kp Kp ep eu b j z (subset zmem)).differentiableAt le_rfl
  have idz:=zero_jac S a h E b j ds dz
  rw [←idz,←Real.norm_eq_abs]
  have en:‖putEntries E‖=‖E‖:=by simp [putEntries,Prod.norm_def]
  calc _≤‖fderiv ℝ F q-fderiv ℝ F z‖*‖putEntries E‖:=(fderiv ℝ F q-fderiv ℝ F z).le_opNorm _
       _≤_:=by rw [en];exact mul_le_mul_of_nonneg_right ja (norm_nonneg _)

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.uniform_scatter_derivative
