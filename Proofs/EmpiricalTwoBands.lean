import Self_Normalized_Bootstrap
noncomputable section
open MeasureTheory ProbabilityTheory Finset Real Filter
open scoped BigOperators
namespace SelfNormalized.EmpiricalTwoBands
open EmpiricalFrequency

/-- The probability law of a single index used for a centered empirical resample. -/
def indexLaw (n:ℕ) [NeZero n] : Measure (Fin n) :=
  (PMF.uniformOfFintype (Fin n)).toMeasure

instance (n:ℕ) [NeZero n] : IsProbabilityMeasure (indexLaw n) :=
  PMF.toMeasure.isProbabilityMeasure _

theorem integral_index (n:ℕ) [NeZero n] (f:Fin n→ℂ) :
    (∫ i,f i ∂indexLaw n)=average f id :=by
  unfold indexLaw EmpiricalFrequency.average
  rw [PMF.integral_eq_sum]
  simp [PMF.uniformOfFintype_apply,Complex.real_smul,←Finset.mul_sum]

def cost (n k:ℕ)(L R e:ℝ) : ℝ :=
  ((⌈2*L*R⌉₊+1:ℕ):ℝ)^k*4*rexp (-(n:ℝ)*e^2/64)

def bad {n k:ℕ} {Ω:Type*}(v:Fin k→Ω→ℝ)(B:Set (Fin k→ℝ))(r:ℝ) :
    Set (Fin n→Ω) := {x | ∃ t∈B,r≤‖average (liftedPhase v t) x‖}

/-- On a bounded component this controls both empirical levels, with one
common row index for all features. The second estimate holds for each good
realized original sample, including a discrete empirical parent. -/
theorem two_level {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (n k:ℕ) [NeZero n] (v:Fin k→Ω→ℝ) (hm:∀ i,Measurable (v i))
    (K R L ρ e:ℝ) (hK:0≤K)(hR:0≤R)(hL:0<L)(he:0<e)(he':e≤1)
    (bd:∀i y,|v i y|≤K)(mesh:2*(k:ℝ)*K≤e*L)
    (B:Set (Fin k→ℝ))(box:∀t∈B,∀i,|t i|≤R)
    (gap:∀t∈B,‖∫y,liftedPhase v t y ∂μ‖≤ρ) :
    (Measure.pi (fun _:Fin n=>μ)).real (bad v B (ρ+3*e))≤cost n k L R e ∧
    ∀x:Fin n→Ω,x∉bad v B (ρ+3*e) →
      (Measure.pi (fun _:Fin n=>indexLaw n)).real
        {r | (fun i=>x (r i))∈bad v B ((ρ+3*e)+3*e)} ≤cost n k L R e :=by
  have npos:=NeZero.pos n
  refine ⟨empirical_lifted_gap μ n k npos v hm K R L ρ e hK hR hL he he' bd mesh B box gap,?_⟩
  intro x hx
  let w:=fun i (j:Fin n)=>v i (x j)
  have ig(t)(ht:t∈B):‖∫j,liftedPhase w t j ∂indexLaw n‖≤ρ+3*e:=by
    rw [integral_index]
    by_contra! h
    apply hx
    exact ⟨t,ht,h.le⟩
  exact empirical_lifted_gap (indexLaw n) n k npos w (fun _=>measurable_of_finite _)
    K R L (ρ+3*e) e hK hR hL he he' (fun i j=>bd i (x j)) mesh B box ig

end SelfNormalized.EmpiricalTwoBands
#print axioms SelfNormalized.EmpiricalTwoBands.two_level
