import SelfNormalized.Section822RankEnvelope

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q r η:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
variable {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}



open Section811.Bridge

theorem scalar_score_neg (x:Rows n 1):
    OrdinaryWildThreeHalves.score (-x) = -OrdinaryWildThreeHalves.score x:=by
  have e:(univ:Finset (Fin 1))={0}:=by decide
  simp [OrdinaryWildThreeHalves.score,e,OrdinaryWildThreeHalves.column,neg_div]

/-- A positive lower cutoff cannot in general certify the requested
nominal upper bound, already for scalar symmetric rows. This concerns
the enclosing decision set, not the bootstrap coverage itself. -/
theorem floor_obstruction {P:ProbabilityMeasure (Vec 1)}
    (sym:MeasurePreserving (fun y:Vec 1=> -y) (P:Measure _) (P:Measure _))
    (A:Matrix (Fin 1) (Fin 1) ℝ) (ν:ProbabilityMeasure ℝ)
    (rp:0<r) (L:ℝ) (ep:0<η) (V:Rows n 1→ℝ) (T:Rows n 1×Vec n→ℝ)
    (vn:∀x,0≤V x) (a:ℝ):
    1/2≤(sample P n).real (rankHigh P A ν r L η V T a) ∧
    1/2≤(sample P n).real (acceptHigh4 P A ν r L η V T a) ∧
    1/2≤(sample P n).real (acceptHigh P A ν r L η V T a):=by
  let F:=fun x:Rows n 1=> -x
  have mp:MeasurePreserving F (sample P n) (sample P n):=
    measurePreserving_pi _ _ (f:=fun _ y=> -y) (fun _=>sym)
  let E:={x:Rows n 1|OrdinaryWildThreeHalves.score x<r}
  have em:MeasurableSet E:=measurableSet_lt score_measurable measurable_const
  have eq:(sample P n).real (F ⁻¹' E)=(sample P n).real E:=
    congrArg ENNReal.toReal (mp.measure_preimage em.nullMeasurableSet)
  have all:E∪(F ⁻¹' E)=Set.univ:=by
    apply Set.eq_univ_iff_forall.mpr;intro x
    change OrdinaryWildThreeHalves.score x<r ∨ OrdinaryWildThreeHalves.score (-x)<r
    rw [scalar_score_neg]
    by_cases h:OrdinaryWildThreeHalves.score x<r
    · exact Or.inl h
    exact Or.inr (by linarith)
  have h:=measureReal_union_le (μ:=sample P n) E (F ⁻¹' E)
  rw [all,measureReal_univ_eq_one,eq] at h
  have a0:1/2≤(sample P n).real E:=by linarith
  refine ⟨a0.trans (measureReal_mono ?_),a0.trans (measureReal_mono ?_),
    a0.trans (measureReal_mono ?_)⟩
  all_goals
    intro x hx
    left
    change OrdinaryWildThreeHalves.score x<r at hx
    simp only [early4,early,below,if_pos hx]
    linarith only [vn x,ep]

end OrdinaryWildThreeHalves.EvenFit.One
