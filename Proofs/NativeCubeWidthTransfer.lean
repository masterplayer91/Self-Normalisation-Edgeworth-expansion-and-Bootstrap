import NativePriceOccupation
import TwoStageCoverage
open MeasureTheory Set Real Filter
open scoped BigOperators ContDiff Classical
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments OrdinaryCLT EmpiricalOrdinary EmpiricalOrdinary.AnyBand EmpiricalReservoir CubeDensityChart EmpiricalCube BootstrapInterpolation
open PolynomialBandShift (Frame)
variable {Θ:Type}[NormedAddCommGroup Θ][NormedSpace ℝ Θ][FiniteDimensional ℝ Θ][CompleteSpace Θ][MeasurableSpace Θ][BorelSpace Θ]

def smoothCube {p k n}(F:Frame p k 4)(w:EV k×Θ→Vec p)(h:ℝ)(t:Θ)(x:Rows n p):Prop:=
  let y:=∑i,physicalLift F h (x i)
  ∀j,|y (packedLin F j)|≤widthOnState F w h t y j

def chartWidthAgreement {p k n}(F:Frame p k 4)(w:EV k×Θ→Vec p)(h:ℝ)(t:Θ)(W:ℝ)(E:Set (Rows n p))(x:Rows n p):Prop:=
  let y:=∑i,physicalLift F h (x i)
  ∃V:Vec p,(x∈E ↔ ∀j,|y (packedLin F j)|≤V j) ∧ ∀j,|V j-widthOnState F w h t y j|≤W*sixthPrice x

/-- A same-sample perturbation of all the faces by O(Jx) changes the entire
cube probability by O(n⁻²), under the paper's polynomial moment and genuine
window hypotheses. Agreement is only required outside the displayed exception. -/
theorem native_cube_width_transfer {p k:ℕ}[NeZero k](F:Frame p k 4){b ρ R W:ℝ}(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(wp:0≤W)
    (w:EV k×Θ→Vec p)(wd:ContDiff ℝ 2 w)(cut:∀v,R<‖v‖→∀j,w v j=1):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop, ∀P:RowLaw p,∀{M:ℝ},0≤M→standardRows P→momentBound P 6 M→localBand F P b ((n:ℝ)^9) ρ→
    ∀t:Θ,∀E Z:Set (Rows n p),
    let h:=(sqrt (n:ℝ))⁻¹;let μ:=(Measure.pi (fun _:Fin n=>(P:Measure (Vec p))))
    (∀x∉Z,chartWidthAgreement F w h t W E x)→
    |μ.real E-μ.real {x|smoothCube F w h t x}|≤μ.real Z+C*(1+(p:ℝ)*M)/(n:ℝ)^2:=by
  classical
  choose C cp bound using (fun j:Fin p×Bool=>native_price_occupation F bp r0 r1 wp j.1 j.2 w wd cut)
  let J:=1+∑i,C i
  have positive:0≤∑i,C i:=Finset.sum_nonneg (fun i _=>(cp i).le)
  refine ⟨J,by dsimp only [J];linarith only [positive],?_⟩
  filter_upwards [Filter.eventually_all.mpr bound,eventually_ge_atTop (2:ℕ)] with n hz n₂
  let m:=n/2;let l:=n-m
  have mpos:0<m:=by dsimp [m];omega
  have lpos:0<l:=by dsimp [l,m];omega
  letI:NeZero m:=⟨mpos.ne'⟩;letI:NeZero l:=⟨lpos.ne'⟩
  have eq:m+l=n:=by dsimp [m,l];omega
  have mp:n≤4*m:=by dsimp [m];omega
  have lp:n≤4*l:=by dsimp [m,l];omega
  intro P M m0 std mom band t E Z h μ fit
  let faces:Fin p×Bool→Set (Rows n p):=fun j=>{x| |packedMargin F w h t j.1 j.2 (∑i,physicalLift F h (x i))|≤W*sixthPrice x}
  let shells:=⋃j,faces j
  have cubeLim(j:Fin p×Bool):μ.real (faces j)≤C j*(1+(p:ℝ)*M)/(n:ℝ)^2:=by
    have z:=hz j m l eq mp lp P m0 std mom band t 0
    rw [eq] at z
    simpa only [μ,faces,zero_add,h] using z
  have bs:μ.real shells≤J*(1+(p:ℝ)*M)/(n:ℝ)^2:=by
    apply (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum (fun j _=>cubeLim j)).trans _)
    simp_rw [div_eq_mul_inv];rw [←Finset.sum_mul,←Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp only [J];linarith only [positive]
  let T:={x:Rows n p|smoothCube F w h t x}
  have same(x:Rows n p)(xz:x∉Z)(xs:x∉shells):x∈E↔x∈T:=by
    obtain ⟨V,exactRule,close⟩:=fit x xz
    let y:=∑i,physicalLift F h (x i)
    let U:=widthOnState F w h t y
    have separated(j:Fin p)(sg:Bool):W*sixthPrice x < |signedFace sg (y (packedLin F j))-U j|:=by
      apply lt_of_not_ge;intro no;exact xs (Set.mem_iUnion.mpr ⟨(j,sg),no⟩)
    have equal(j:Fin p): |y (packedLin F j)|≤V j ↔ |y (packedLin F j)|≤U j:=by
      let z:=y (packedLin F j)
      have ub:W*sixthPrice x < abs (|z|-U j):=by
        by_cases nn:0≤z
        · rw [abs_of_nonneg nn];exact separated j true
        · rw [abs_of_neg (lt_of_not_ge nn)];exact separated j false
      have near:|V j-U j|≤W*sixthPrice x:=close j
      change |z|≤V j ↔ |z|≤U j
      by_cases low:|z|≤U j
      · rw [abs_of_nonpos (sub_nonpos.mpr low)] at ub
        exact iff_of_true (by linarith only [ub,(abs_le.mp near).1]) low
      · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge low))] at ub
        exact iff_of_false (by intro h;linarith only [h,ub,(abs_le.mp near).2]) low
    exact exactRule.trans (forall_congr' equal)
  have bl:μ.real (Z∪shells)≤μ.real Z+J*(1+(p:ℝ)*M)/(n:ℝ)^2:=(measureReal_union_le ..).trans (add_le_add_left bs _)
  have g:=sandwich_price μ E T T (Z∪shells) (μ.real T) _ 0 bl ⟨by linarith,by linarith⟩
    (fun x hx=>⟨(same x (not_or.mp hx).1 (not_or.mp hx).2).mpr,(same x (not_or.mp hx).1 (not_or.mp hx).2).mp⟩)
  simpa only [zero_add] using g
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.native_cube_width_transfer
