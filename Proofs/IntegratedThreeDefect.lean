import PhysicalThreeJet
import RetainedSixthBudget
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
open BootstrapInterpolation

abbrev ThreeRows (Ω : Type*) := Ω×Ω×Ω
abbrev TripleChoice := Fin 3→Bool

/-- Integrate the actual tensor Taylor remainder over three independent rows
and their eight signed replacement branches. Its binomially weighted cost is
at most a constant times M₂² M₆/n². Dependence within each row is unrestricted. -/
theorem integrated_three_defect_zero_slots {Ω E:Type*}[MeasurableSpace Ω][NormedAddCommGroup E][NormedSpace ℝ E]
    (μ:Measure Ω)[IsProbabilityMeasure μ](n:ℕ)[NeZero n]{h H:ℝ}
    (hp:0≤h)(sc:(n:ℝ)*h^2=1)(Hp:0≤H)(W:Ω→ℝ)(wp:∀x,0≤W x)
    (wi:∀k:ℕ,k≤6→Integrable (fun x=>W x^k) μ)
    (f:TripleChoice→ThreeRows Ω→E→ℝ)(v:Fin 3→Bool→Ω→E)(bd:∀i b x,‖v i b x‖≤h*W x)
    (smooth:∀b w,ContDiff ℝ 10 (f b w))
    (bound:∀b (w:ThreeRows Ω),∀s∈RowBox,∀t∈RowBox,∀u∈RowBox,‖iteratedFDeriv ℝ 10 (f b w)
        (axisPoint 0 (v 0 (b 0) w.1) (v 1 (b 1) w.2.1) (v 2 (b 2) w.2.2) s t u)‖≤H)
    (zero:∀b (w:ThreeRows Ω), physicalJet (f b w) 0 (v 0 (b 0) w.1) (v 1 (b 1) w.2.1)
      (v 2 (b 2) w.2.2) 3 3 3 0 0 0=0)
    (sgn:TripleChoice→ℝ)(unit:∀b,|sgn b|≤1):
    let ν:=μ.prod (μ.prod μ)
    let Rem:=fun b (w:ThreeRows Ω)=>threeRem (physicalJet (f b w) 0
      (v 0 (b 0) w.1) (v 1 (b 1) w.2.1) (v 2 (b 2) w.2.2))
    (n.choose 3:ℝ)*|∑b:TripleChoice,sgn b*(∫w,Rem b w ∂ν)|≤
      24*H*(∫x,W x^2 ∂μ)^2*(∫x,W x^6 ∂μ)/(n:ℝ)^2 := by
  intro ν Rem
  let M:=fun j:ℕ=>∫x,W x^j ∂μ
  have pos(i):0≤M i:=integral_nonneg fun w=>pow_nonneg (wp w) _
  let mon:=fun (i j k:ℕ)(w:ThreeRows Ω)=>W w.1^i*(W w.2.1^j*W w.2.2^k)
  have im(i j k:ℕ)(l:i≤6)(r:j≤6)(s:k≤6):Integrable (mon i j k) ν:=
    (wi i l).mul_prod ((wi j r).mul_prod (wi k s))
  have val(i j k:ℕ):(∫w,mon i j k w ∂ν)=M i*(M j*M k):=by
    dsimp only [mon,ν,M];rw [integral_prod_mul (fun x=>W x^i) (fun w:Ω×Ω=>W w.1^j*W w.2^k),integral_prod_mul (fun x=>W x^j) (fun x=>W x^k)]
  let G:=fun w=>mon 4 3 3 w+mon 3 4 3 w+mon 3 3 4 w
  have iG:Integrable G ν:=((im 4 3 3 (by decide) (by decide) (by decide)).add
      (im 3 4 3 (by decide) (by decide) (by decide))).add (im 3 3 4 (by decide) (by decide) (by decide))
  have vG:(∫w,G w ∂ν)=3*M 3^2*M 4:=by
    have e₁:=integral_add ((im 4 3 3 (by decide) (by decide) (by decide)).add
      (im 3 4 3 (by decide) (by decide) (by decide))) (im 3 3 4 (by decide) (by decide) (by decide))
    have e₂:=integral_add (im 4 3 3 (by decide) (by decide) (by decide)) (im 3 4 3 (by decide) (by decide) (by decide))
    simp only [Pi.add_apply] at e₁
    change (∫w,mon 4 3 3 w+mon 3 4 3 w+mon 3 3 4 w ∂ν)=_
    rw [e₁,e₂,val,val,val];ring
  have one(b:TripleChoice)(w:ThreeRows Ω): |Rem b w|≤H*h^10*G w:=by
    have p:=physical_three_taylor_zero (smooth b w) 0 _ _ _ Hp (bound b w) (zero b w)
    have w₁:=wp w.1;have w₂:=wp w.2.1;have w₃:=wp w.2.2
    apply p.trans
    calc _ ≤ H*(h*W w.1)^4*(h*W w.2.1)^3*(h*W w.2.2)^3+
             H*(h*W w.1)^3*(h*W w.2.1)^4*(h*W w.2.2)^3+
             H*(h*W w.1)^3*(h*W w.2.1)^3*(h*W w.2.2)^4 :=by gcongr <;> first | apply bd | positivity
         _ = _ :=by dsimp only [G,mon];ring
  have integ(b:TripleChoice): |∫w,Rem b w ∂ν| ≤ H*h^10*(3*M 3^2*M 4):=by
    have z:=norm_integral_le_of_norm_le (f:=Rem b) (iG.const_mul (H*h^10)) (ae_of_all ν (fun w=>by simpa only [Real.norm_eq_abs] using one b w))
    rw [integral_const_mul,vG,Real.norm_eq_abs] at z
    exact z
  have all: |∑b:TripleChoice,sgn b*(∫w,Rem b w ∂ν)| ≤ 8*(H*h^10*(3*M 3^2*M 4)):=by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (g:=fun _:TripleChoice=>H*h^10*(3*M 3^2*M 4)) (fun b _=>?_)).trans_eq ?_
    · simp [TripleChoice,Fintype.card_fin]
    · rw [abs_mul];exact (mul_le_mul (unit _) (integ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have ir:=retained_interpolation μ W wp wi
  have priced:=(retained_sixth_budget (n:=n) hp sc (pos 2) (pos 3) (pos 4) (pos 5) (pos 6) ir.1 ir.2.1 ir.2.2).2.2
  have final:=mul_le_mul_of_nonneg_left priced (show 0≤8*H by positivity)
  exact (mul_le_mul_of_nonneg_left all (Nat.cast_nonneg _)).trans (by convert final using 1 <;> ring)


theorem integrated_three_defect_zero {Ω E:Type*}[MeasurableSpace Ω][NormedAddCommGroup E][NormedSpace ℝ E]
    (μ:Measure Ω)[IsProbabilityMeasure μ](n:ℕ)[NeZero n]{h H:ℝ}
    (hp:0≤h)(sc:(n:ℝ)*h^2=1)(Hp:0≤H)(W:Ω→ℝ)(wp:∀x,0≤W x)
    (wi:∀k:ℕ,k≤6→Integrable (fun x=>W x^k) μ)
    (f:TripleChoice→ThreeRows Ω→E→ℝ)(v:Bool→Ω→E)(bd:∀b x,‖v b x‖≤h*W x)
    (smooth:∀b w,ContDiff ℝ 10 (f b w))
    (bound:∀b (w:ThreeRows Ω),∀s∈RowBox,∀t∈RowBox,∀u∈RowBox,‖iteratedFDeriv ℝ 10 (f b w)
        (axisPoint 0 (v (b 0) w.1) (v (b 1) w.2.1) (v (b 2) w.2.2) s t u)‖≤H)
    (zero:∀b (w:ThreeRows Ω), physicalJet (f b w) 0 (v (b 0) w.1) (v (b 1) w.2.1)
      (v (b 2) w.2.2) 3 3 3 0 0 0=0)
    (sgn:TripleChoice→ℝ)(unit:∀b,|sgn b|≤1):
    let ν:=μ.prod (μ.prod μ)
    let Rem:=fun b (w:ThreeRows Ω)=>threeRem (physicalJet (f b w) 0
      (v (b 0) w.1) (v (b 1) w.2.1) (v (b 2) w.2.2))
    (n.choose 3:ℝ)*|∑b:TripleChoice,sgn b*(∫w,Rem b w ∂ν)|≤
      24*H*(∫x,W x^2 ∂μ)^2*(∫x,W x^6 ∂μ)/(n:ℝ)^2 :=by
  exact integrated_three_defect_zero_slots μ n hp sc Hp W wp wi f (fun _=>v) (fun _=>bd) smooth bound zero sgn unit

theorem integrated_three_defect {Ω E:Type*}[MeasurableSpace Ω][NormedAddCommGroup E][NormedSpace ℝ E]
    (μ:Measure Ω)[IsProbabilityMeasure μ](n:ℕ)[NeZero n]{h H:ℝ}
    (hp:0≤h)(sc:(n:ℝ)*h^2=1)(Hp:0≤H)(W:Ω→ℝ)(wp:∀x,0≤W x)
    (wi:∀k:ℕ,k≤6→Integrable (fun x=>W x^k) μ)
    (f:TripleChoice→ThreeRows Ω→E→ℝ)(v:Bool→Ω→E)(bd:∀b x,‖v b x‖≤h*W x)
    (smooth:∀b w,ContDiff ℝ 10 (f b w))
    (bound:∀b (w:ThreeRows Ω),∀s∈RowBox,∀t∈RowBox,∀u∈RowBox,‖iteratedFDeriv ℝ 10 (f b w)
        (axisPoint 0 (v (b 0) w.1) (v (b 1) w.2.1) (v (b 2) w.2.2) s t u)‖≤H)
    (even:∀b (w:ThreeRows Ω) s t u,
      f b w (axisPoint 0 (v (b 0) w.1) (v (b 1) w.2.1) (v (b 2) w.2.2) s t u)=
      f b w (axisPoint 0 (v (b 0) w.1) (v (b 1) w.2.1) (v (b 2) w.2.2) (-s) (-t) (-u)))
    (sgn:TripleChoice→ℝ)(unit:∀b,|sgn b|≤1):
    let ν:=μ.prod (μ.prod μ)
    let Rem:=fun b (w:ThreeRows Ω)=>threeRem (physicalJet (f b w) 0
      (v (b 0) w.1) (v (b 1) w.2.1) (v (b 2) w.2.2))
    (n.choose 3:ℝ)*|∑b:TripleChoice,sgn b*(∫w,Rem b w ∂ν)|≤
      24*H*(∫x,W x^2 ∂μ)^2*(∫x,W x^6 ∂μ)/(n:ℝ)^2 := by
  apply integrated_three_defect_zero μ n hp sc Hp W wp wi f v bd smooth bound _ sgn unit
  intro b w;exact (physical_333 (smooth b w) 0 _ _ _).trans (CubeDensityChart.third_odd_jet 3 3 3 _ (even b w) (by decide))

end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.integrated_three_defect
