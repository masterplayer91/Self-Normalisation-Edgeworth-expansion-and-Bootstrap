import SingleMarkedLaw
namespace SelfNormalized.FullSingleLimit
open MeasureTheory ProbabilityTheory Set Real CountedTailExpansion
open PositiveScalar ActualOneMark MomentSeparation SharpArbitraryMarks Student SingleMarkedLaw Filter DeletedGaussianTail
open scoped ENNReal Topology
noncomputable section
abbrev base (m:ℕ):= (iidNormal m).prod (gaussianReal 0 1)
instance (m:ℕ):IsProbabilityMeasure (base m):=Measure.prod.instIsProbabilityMeasure _ _
theorem shift (m:ℕ) (d x:ℝ) :
 (joint m (gaussianReal d 1) x).toReal =
 (base m).real {t|x<stat t.1 (t.2+d)} := by
 have g:MeasurePreserving (fun z:ℝ=>z+d) (gaussianReal 0 1) (gaussianReal d 1):=
   ⟨by fun_prop,by rw [gaussianReal_map_add_const];simp⟩
 have h:MeasurePreserving (Prod.map id (fun z:ℝ=>z+d)) (base m) ((iidNormal m).prod (gaussianReal d 1)):=
   (MeasurePreserving.id _).prod g
 exact congrArg ENNReal.toReal (h.measure_preimage (measurable_event m x).nullMeasurableSet).symm

variable {I:Type*} [Fintype I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
theorem limit (W:Weights I) (a:I→ℝ) (m:ℕ→ℕ) (x:ℕ→ℝ) (hm:Tendsto m atTop atTop) (hx:Tendsto x atTop atTop)
 (big:Tendsto (fun n=>(m n:ℝ)/(x n)^4) atTop atTop) :
 Tendsto (fun n=>fixed (m n+1) 1 (scaled W a 1 (sqrt (m n)/x n) 1) (x n)/Q (x n))
 atTop (𝓝 (average W (SharpSeparation.growingResponse ∘ a))) := by
 classical
 have h:=ActualMarkSeparation.tail (fun n=>base (m n)) m x (fun _=>Prod.fst) (fun _=>Prod.snd) hm hx big
    (fun n=>⟨measurable_fst,by simp [base]⟩) (fun n=>⟨measurable_snd,by simp [base]⟩) W a
 apply h.congr
 intro n
 congr 1
 let A:=sqrt (m n)/x n
 letI :=row_prob W a (by norm_num : (0:ℝ)≤1) (by norm_num) A 1
 rw [singleton,fully_marked,ENNReal.toReal_sum]
 · unfold ActualMarkSeparation.single MomentSeparation.average
   apply Finset.sum_congr rfl
   intro j _
   have f(d:ℝ):joint (m n) (gaussianReal d 1) (x n)≠⊤:=measure_ne_top _ _
   simp only [ENNReal.toReal_mul,ENNReal.toReal_add (f _) (f _),ENNReal.toReal_ofReal (W.positive j).le,
     ENNReal.toReal_ofReal (by norm_num:0≤(1/2:ℝ)),shift]
   unfold ActualMarkSeparation.shifted
   rw [show A*a j=a j*sqrt (m n)/x n by dsimp [A];ring,show -(a j*sqrt (m n)/x n)= -a j*sqrt (m n)/x n by ring]
   ring
 · intro j _
   apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
   apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
   exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩
end
end SelfNormalized.FullSingleLimit
#print axioms SelfNormalized.FullSingleLimit.limit
