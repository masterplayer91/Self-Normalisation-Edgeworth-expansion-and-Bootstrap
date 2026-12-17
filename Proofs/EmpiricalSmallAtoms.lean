import ParabolicCover
import PlaneConcentration
open MeasureTheory Real Set Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalTube
open Experiments EmpiricalDensity EmpiricalJitterRoot Specification
variable {n p:ℕ}
def liftLaw (μ:Measure (Vec p))(j:Fin p):Measure Plane:=μ.map (fun x=>lift₂ (x j))
private theorem lift_cont:Continuous lift₂:=by unfold lift₂ pt;fun_prop
instance liftLaw_probability (μ:Measure (Vec p))[IsProbabilityMeasure μ](j:Fin p):IsProbabilityMeasure (liftLaw μ j):=
  isProbabilityMeasure_map (lift_cont.comp (continuous_apply j)).measurable.aemeasurable
theorem scaled_law (μ:Measure (Vec p))(j:Fin p)[IsProbabilityMeasure μ]:
    MeasurePreserving (fun x:Rows n p=>(sqrt (n:ℝ))⁻¹ • loc (fun i=>x i j))
      (Measure.pi fun _:Fin n=>μ) (liftSumLaw (liftLaw μ j) n):=by
  let H:=fun x:Vec p=>lift₂ (x j)
  let R:=fun x:Fin n→Plane=>(sqrt (n:ℝ))⁻¹ • ∑i,x i
  let U:=fun x:Rows n p=>fun i=>H (x i)
  have hH:Measurable H:=(lift_cont.comp (continuous_apply j)).measurable
  have hR:Measurable R:=by unfold R;fun_prop
  have hU:MeasurePreserving U (Measure.pi fun _:Fin n=>μ) (Measure.pi fun _:Fin n=>liftLaw μ j):=
    measurePreserving_pi _ _ (f:=fun _:Fin n=>H) (fun _=>⟨hH,rfl⟩)
  exact (show MeasurePreserving R (Measure.pi fun _:Fin n=>liftLaw μ j) (liftSumLaw (liftLaw μ j) n) from ⟨hR,rfl⟩).comp hU

/-- Conditional concentration of a genuine coordinate of the empirical
self-normalized resample. The finite-annulus Fourier condition can hold even
for a discrete empirical law. V bounds the Euclidean norm of the column. -/
theorem coordinate_atom (μ:Measure (Vec p))[IsProbabilityMeasure μ](j:Fin p)(hn:0<n)
    {b D ρ V h r δ t:ℝ}(bp:0<b)(Dlo:2*b≤D)(rlo:0≤ρ)(rhi:ρ<1)
    (gap:∀u:Plane,b≤‖u‖→‖u‖≤D→‖charFun (liftLaw μ j) u‖≤ρ)
    (hp:0<h)(rp:0<r)(dp:0≤δ)(width:δ*V+(|t|+2*V)*h≤sqrt n*r):
    let c:=(1-ρ^2)/(8*b^2)
    (Measure.pi (fun _:Fin n=>μ)).real {x:Rows n p|length (fun i=>x i j)≤V ∧ |Deletion.root (fun i=>x i j)-t|≤δ} ≤
       (⌊V/h⌋₊+1:ℕ)* (exp 1*(r^2/c+exp (-c*(n*b^2))+2*exp (-(r^2/2)*(D*sqrt n)^2))):=by
  intro c
  let K:=⌊V/h⌋₊+1
  let L:=Measure.pi fun _:Fin n=>μ
  let Z:=fun x:Rows n p=>(sqrt (n:ℝ))⁻¹ • loc (fun i=>x i j)
  let centers:=fun k:Fin K=>(sqrt (n:ℝ))⁻¹ • curve t ((k:ℕ)*h)
  let face:=fun k:Fin K=>Z ⁻¹' Metric.closedBall (centers k) r
  have sqp:0<sqrt (n:ℝ):=sqrt_pos.mpr (by exact_mod_cast hn)
  have sub:{x:Rows n p|length (fun i=>x i j)≤V ∧ |Deletion.root (fun i=>x i j)-t|≤δ}⊆⋃k:Fin K,face k:=by
    rintro x ⟨xV,xh⟩
    obtain ⟨k,hk⟩:=cover (fun i=>x i j) hp dp xV xh
    apply mem_iUnion.mpr ⟨k,?_⟩
    change dist ((sqrt (n:ℝ))⁻¹ • _) ((sqrt (n:ℝ))⁻¹ • _)≤r
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr sqp),←dist_eq_norm,←div_eq_inv_mul,div_le_iff₀ sqp,mul_comm r]
    exact hk.trans width
  have lim(k:Fin K):L.real (face k)≤exp 1*(r^2/c+exp (-c*(n*b^2))+2*exp (-(r^2/2)*(D*sqrt n)^2)):=by
    change ((Measure.pi (fun _:Fin n=>μ)) (Z ⁻¹' _)).toReal≤_
    rw [(scaled_law (n:=n) μ j).measure_preimage measurableSet_closedBall.nullMeasurableSet]
    exact ball_bound (liftLaw μ j) n hn bp Dlo rlo rhi gap rp _
  apply (measureReal_mono sub).trans
  apply (measureReal_iUnion_fintype_le face).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using (sum_le_sum (s:=univ) (fun k _=>lim k))

end SelfNormalized.EmpiricalTube
#print axioms SelfNormalized.EmpiricalTube.coordinate_atom
