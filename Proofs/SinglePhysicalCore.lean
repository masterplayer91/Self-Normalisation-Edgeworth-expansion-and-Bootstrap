import LocalizedPhysicalAgreement
open MeasureTheory Real Set Filter
open scoped BigOperators ContDiff Classical
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification CubeTensorMoments CubeDensityChart EmpiricalReservoir EmpiricalOrdinary
open EmpiricalPrice (spectralClass)
open PolynomialBandShift (Frame)

/-- One smooth, unshifted cube. Only this signed physical distributional
estimate is required of the fourth-grade finite-band comparison. -/
def SingleCubeCore {p k:ℕ}(F:Frame p k 4)(B:RankSymbol p)(D κ K b ρ η:ℝ)(flag:Bool)(w:EV k×(ℝ×ℝ)→Vec p):Prop:=
  ∃A C:ℝ,0<A ∧ 0<C ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw p)(M:ℝ),NativeClass F D κ K b ρ A n M P→∀a∈Icc η (1-η),
    let h:=(sqrt (n:ℝ))⁻¹;let z:=a+(if flag then 0 else B P a/(n:ℝ))
    |(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real {x|smoothCube F w h (h,a) x}-z|≤C*ratePrice n M

theorem charted_from_chosen_core (p:ℕ){k:ℕ}(F:Frame (p+1) k 4)(B:RankSymbol (p+1)){D κ K b ρ η W:ℝ}
    (dp:0<D)(kp:0<κ)(Kp:0<K)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(ep:0<η)(eu:η≤1/2)(wp:0<W)
    {e u i I:ℝ}(i0:0 < i)(I0:0 < I)(child:ChosenPass F D b ρ i I e u)(raw:RawPrimitive F B (2*(D+1)) i I e u η)
    (flag:Bool)(c:Family0 (p+1))(k4:Family4 (p+1))(g:Family33 (p+1))(rep:SignedFamilies B flag c k4 g)
    (w:EV k×(ℝ×ℝ)→Vec (p+1))(wd:ContDiff ℝ 2 w){R:ℝ}(cut:∀v,R<‖v‖→∀j,w v j=1)
    {O:Set (EV k×(ℝ×ℝ))}(op:IsOpen O)(inc:packedCoefficientClass F (spectralClass (p+1) κ K η 1) (1+sqrt k)⊆O)
    (agree:EqOn w (fun z=>qcalibratedWidth (scatterRadius (p+1)) (toScatter0 c) (toScatter4 k4) (toScatter33 g) (packedChart F z)) O)
    (core:SingleCubeCore F B D κ K b ρ η flag w):ChartedPhysical F B D κ K b ρ η W flag:=by
  obtain ⟨U,A,C,up,ap,cp,use⟩:=observed_agreement_chosen p F B dp kp Kp bp r0 r1 ep eu wp i0 I0 child raw flag c k4 g rep w op inc agree
  obtain ⟨G,J,gp,jp,bound⟩:=core
  refine ⟨w,R,U,max A G,max C J,wd,cut,up.le,ap.trans_le (le_max_left ..),cp.trans_le (le_max_left ..),?_⟩
  filter_upwards [use,bound] with n loc est
  intro _ P M parent a ac μ h z
  obtain ⟨Z,cost,agree'⟩:=loc P M (parent.weaken (le_max_left ..))
  have main:=est P M (parent.weaken (le_max_right ..)) a ac
  have pp:0≤ratePrice n M:=(ratePrice_pos parent.nonnegative).le
  refine ⟨(h,a),Z,cost.trans (mul_le_mul_of_nonneg_right (le_max_left ..) pp),main.trans (mul_le_mul_of_nonneg_right (le_max_right ..) pp),?_⟩
  intro x hx s ss
  apply agree' a ac x hx s
  simp only [Finset.mem_insert,Finset.mem_singleton] at ss
  rcases ss with rfl|rfl <;> simp [abs_of_pos wp]
theorem charted_from_single_physical_core (p:ℕ){k:ℕ}(F:Frame (p+1) k 4)(B:RankSymbol (p+1)){D κ K b ρ η W:ℝ}
    (dp:0<D)(kp:0<κ)(Kp:0<K)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(ep:0<η)(eu:η≤1/2)(wp:0<W)
    (raw:∀i I c u:ℝ,0 < i → 0 < I →0<c→0≤u→u<1→RawPrimitive F B (2*(D+1)) i I c u η)
    (flag:Bool)(c:Family0 (p+1))(k4:Family4 (p+1))(g:Family33 (p+1))(rep:SignedFamilies B flag c k4 g)
    (w:EV k×(ℝ×ℝ)→Vec (p+1))(wd:ContDiff ℝ 2 w){R:ℝ}(cut:∀v,R<‖v‖→∀j,w v j=1)
    {O:Set (EV k×(ℝ×ℝ))}(op:IsOpen O)(inc:packedCoefficientClass F (spectralClass (p+1) κ K η 1) (1+sqrt k)⊆O)
    (agree:EqOn w (fun z=>qcalibratedWidth (scatterRadius (p+1)) (toScatter0 c) (toScatter4 k4) (toScatter33 g) (packedChart F z)) O)
    (core:SingleCubeCore F B D κ K b ρ η flag w):ChartedPhysical F B D κ K b ρ η W flag:=by
  obtain ⟨e,u,i,I,e0,u0,u1,i0,I0,child⟩:=inherit_native F dp bp r0 r1
  exact charted_from_chosen_core p F B dp kp Kp bp r0 r1 ep eu wp i0 I0 child (raw i I e u i0 I0 e0 u0 u1) flag c k4 g rep w wd cut op inc agree core

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.charted_from_single_physical_core
