import NativeLiftCore
import OpPhysicalFittedBlock
import NativeMaskScore
import HybridRawSlice
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments EmpiricalOrdinary EmpiricalOrdinary.AnyBand OrdinaryCLT PolynomialBandShift
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][MeasurableSpace E][BorelSpace E][SecondCountableTopology E]

/-- Exact additive shift contributed by centering the compact part of a
lifted physical row. All translated tests remain in the original physical units. -/
theorem group_image_event {p k d:ℕ}(F:Frame p k d)(Q:Measure (V p))[IsProbabilityMeasure Q]
    (I:Type)[Fintype I](h:ℝ)(J:EV k→L[ℝ]E)(A:Set E)(am:MeasurableSet A)(s:E):
    let Y:=fun x=>J (h • rawLift F x)
    let ν:=centeredLiftLaw F Q
    let c:=(Fintype.card I) • J (h • meanVec F Q)
    (Measure.pi (fun _:I=>Q.map Y)).real {y|s+∑i,y i∈A}=
      (finiteGroup I ν h).real {z|c+s+J z∈A}:=by
  intro Y ν c
  have zm:=meas_centerLift F Q
  have rm:Measurable (rawLift F):=(EuclideanSpace.measurableEquiv (Fin k)).symm.measurable.comp
    (measurable_pi_lambda _ (fun i=>meas_feature F i))
  have ym:Measurable Y:=J.continuous.measurable.comp (measurable_const.smul rm)
  have p₁:=measurePreserving_pi (fun _:I=>Q) (fun _:I=>Q.map Y) (f:=fun _=>Y)
    (fun _=>show MeasurePreserving Y Q (Q.map Y) from ⟨ym,rfl⟩)
  have p₂:=measurePreserving_pi (fun _:I=>Q) (fun _:I=>ν) (f:=fun _=>centeredLift F Q)
    (fun _=>show MeasurePreserving (centeredLift F Q) Q ν from ⟨zm,rfl⟩)
  have m₁:MeasurableSet {y:I→E|s+∑i,y i∈A}:=(show Measurable (fun y:I→E=>s+∑i,y i) by fun_prop) am
  have m₂:MeasurableSet {z:EV k|c+s+J z∈A}:=(measurable_const.add J.continuous.measurable) am
  rw [←p₁.measureReal_preimage m₁.nullMeasurableSet]
  unfold finiteGroup
  rw [map_measureReal_apply (by fun_prop) m₂,←p₂.measureReal_preimage ((show Measurable (fun v:I→EV k=>h • ∑i,v i) by fun_prop) m₂).nullMeasurableSet]
  congr 1;ext x
  change s+∑i,Y (x i)∈A ↔ c+s+J (h • ∑i,centeredLift F Q (x i))∈A
  apply iff_of_eq
  apply congrArg (fun v:E=>v∈A)
  simp only [Y,←center_add_mean F Q,smul_add,map_add,sum_add_distrib,c,←Finset.smul_sum,map_sum,sum_const,card_univ]
  simp only [Finset.smul_sum,map_sum]
  abel

/-- Regularized translated cube-face region for every finite index set of
retained iid observations. Window constants are independent of the moments
of the unretained part or the fitted parent. -/
theorem compact_group_fitted {k:ℕ}[NeZero k]{Θ:Type}[NormedAddCommGroup Θ][NormedSpace ℝ Θ][CompleteSpace Θ][ProperSpace Θ]
    (r N G:ℕ)(rp:1≤r)(gN:k+1<G){b ρ α B:ℝ}(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(ap:0<α)(Bp:0<B)
    (g0:(EV k)×Θ→EV k)(sd:ContDiff ℝ (r+1:ℕ) g0)(L:ℝ≥0)(gl:LipschitzWith L g0)
    {M R δ:ℝ}(mp:0≤M)(dp:0<δ)(bound:∀x,‖g0 x‖≤M)(cut:∀x,R<‖x‖→g0 x=0)
    (sm:δ*((L:ℝ)+M)≤1/2)(cert:OperatorCert g0 (r+1:ℕ) δ):
    ∃H D:ℝ, 0≤H ∧ 0≤D ∧ ∀(t:Θ)(D₀:EV k→L[ℝ](EV k)),‖D₀‖≤1→
    ∀(n:ℕ)(I:Type)[Fintype I](ν:Measure (EV k))[IsProbabilityMeasure ν]{h:ℝ},
    0<h→(n:ℝ)*h^2=1→α*(n:ℝ)≤Fintype.card I→G≤Fintype.card I→Fintype.card I≤n→2*b≤(n:ℝ)^9→
    (∀ᵐx ∂ν,∀i,|x i|≤B)→(∀i,∫x,x i ∂ν=0)→
    (∀w:EV k,b≤‖w‖→‖w‖≤(n:ℝ)^9→‖charFun ν w‖≤ρ)→
    ∀(q:Fin N→(EV k→L[ℝ]ℝ))(v:Fin N→EV k),(∀j,‖q j‖≤1)→(∀j,‖v j‖≤1)→(∀j,q j (v j)=1)→
    ∀U:OperatorFrozenFit E k N D₀ δ,
    ∃g:E→ℝ,(∀s,0≤g s ∧ g s≤1) ∧ ContDiff ℝ r g ∧ (∀j≤r,∀s,‖iteratedFDeriv ℝ j g s‖≤H) ∧
      ∀s,|(finiteGroup I ν h).real (U.region (fun x=>g0 (x,t)) q s)-g s|≤D/(n:ℝ)^7:=by
  have gp:0<(G:ℝ):=by exact_mod_cast (by omega : 0<G)
  obtain ⟨H,D,reg⟩:=operator_physical_fitted_continuation (S:=E) r N G rp gN bp r0 r1
    (show 0<α/(2*G) by positivity) zero_lt_one Bp g0 sd L gl M R δ mp dp bound cut sm cert
  refine ⟨max 0 H,max 0 D,le_max_left ..,le_max_left ..,?_⟩
  intro t D₀ dn n I _ ν _ h hp hs low large upper band supp cent gap q v qn vn qv U
  obtain ⟨sizes,tot,hi,lo⟩:=balanced_groups (by omega : 0<G) large
  have ml(i):α/(2*G)*(n:ℝ)≤(sizes i:ℝ):=by
    calc _=(α*n)/(2*G):=by ring
         _≤(Fintype.card I:ℝ)/(2*G):=div_le_div_of_nonneg_right low (by positivity)
         _≤_:=lo i
  let go:=reg t D₀ dn n sizes ν hp hs ml (fun i=>(hi i).trans upper) band supp cent gap q v qn vn qv U.u U.a U.T U.tp U.e U.ep U.es U.A U.aa U.ax
  let laws:=fun i=>groupLaw ν (sizes i) h
  have eqp:finiteGroup I ν h=sumGroups laws:=join_groups I ν h sizes tot
  refine ⟨_,go.1,go.2.1,fun j jr s=>(go.2.2.1 s j jr).trans (le_max_right ..),?_⟩
  intro s;rw [eqp]
  exact (go.2.2.2 s).trans (div_le_div_of_nonneg_right (le_max_right ..) (by positivity))

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.group_image_event
#print axioms SelfNormalized.EmpiricalReservoir.compact_group_fitted
