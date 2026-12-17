import SelfNormalized.Section828Moving
import SelfNormalized.Section827TubeInterval

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)
open SelfNormalized.CubeDensityChart
set_option maxHeartbeats 1800000
variable {n p m : ℕ} {b ρ c M a t u s U B L d r H T η V κ D F A J : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n]
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ} {d₀:Rows n p}

variable {f:Rows n p→ℝ}

/-- The conditional quantile can be replaced by a measurable function of
the observed moments. The exceptional set may be an outer-measure set. -/
theorem level_error (P:RowLaw p) {S:Set (Rows n p)}
    (near:∀x∉S,|displacement a x-(a-f x)|≤b*sixthWidth x):
    |coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a -
      (sample P n).real {x|rawRank x≤f x}|≤
      (sample P n).real S+(sample P n).real (badScatter P n D)+
      (sample P n).real {x|x∈stableScatter P n D ∧ |rawRank x-f x|≤b*sixthWidth x}:=by
  let E:={x:Rows n p|twoRun runOneLaw runTwoLaw x a}
  let F:={x:Rows n p|rawRank x≤f x}
  let Q:=sample P n
  let V:={x|x∈stableScatter P n D ∧ |rawRank x-f x|≤b*sixthWidth x}
  let G:=S∪badScatter P n D∪V
  have ge:Q.real G≤Q.real S+Q.real (badScatter P n D)+Q.real V:=
    (measureReal_union_le ..).trans (add_le_add (measureReal_union_le ..) le_rfl)
  have eq(x:Rows n p)(h:x∉G):x∈E ↔ x∈F:=by
    have d:=abs_le.mp (near x (fun e=>h (Or.inl (Or.inl e))))
    have u:b*sixthWidth x < |rawRank x-f x|:=
      lt_of_not_ge (fun v=>h (Or.inr ⟨fun e=>h (Or.inl (Or.inr e)),v⟩))
    change rawRank x≤(8*runQuantile runOneLaw x a-5*runQuantile runTwoLaw x a)/3↔rawRank x≤f x
    unfold displacement at d
    rcases lt_abs.mp u with l|l
    · constructor <;> intro h' <;> linarith only [d.1,d.2,l,h']
    constructor <;> intro h' <;> linarith only [d.1,d.2,l,h']
  have e:E⊆F∪G:=fun x h=>or_iff_not_imp_right.mpr fun g=>(eq x g).mp h
  have v:F⊆E∪G:=fun x h=>or_iff_not_imp_right.mpr fun g=>(eq x g).mpr h
  have l:Q.real E≤Q.real F+Q.real G:=(measureReal_mono e).trans (measureReal_union_le ..)
  have r:Q.real F≤Q.real E+Q.real G:=(measureReal_mono v).trans (measureReal_union_le ..)
  change |Q.real E-Q.real F|≤Q.real S+Q.real (badScatter P n D)+Q.real V
  rw [abs_le]; constructor <;> linarith only [l,r,ge]

#print axioms level_error

end SelfNormalized.TwoRunBounds.Pop
end
