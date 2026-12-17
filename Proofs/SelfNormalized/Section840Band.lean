import SelfNormalized.Section840Noise
import SelfNormalized.Section840SignedTarget
import SelfNormalized.Section839PopulationDensity
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open Motion Section811
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}


def band (Z:Vec p→Vec k) (s d:ℝ):Set (Vec p):=
  {w|∀j,s-2*d≤Z w j} \ {w|∀j,s+2*d≤Z w j}

theorem band_meas (Z:Vec p→Vec k) (zm:Measurable Z) (s d:ℝ):
    MeasurableSet (band Z s d):=
  (zm (orthant_measurable (flatCut (s-2*d)))).diff (zm (orthant_measurable (flatCut (s+2*d))))

theorem noise_mass {v:ℝ≥0} (vp:v≠0) {d:ℝ} (dn:0≤d):
    (jitterLaw k 1).real {y|∃j,d/√(v:ℝ)≤|y j|} ≤noiseCost k v d:=by
  have pos:0<(v:ℝ):=NNReal.coe_pos.mpr (pos_of_ne_zero vp)
  have c:=jitter_exception (k:=k) 1 (by norm_num) (div_nonneg dn (sqrt_nonneg (v:ℝ)))
  apply c.trans_eq
  unfold noiseCost
  rw [div_pow,sq_sqrt pos.le,NNReal.coe_one];congr 2;field_simp;exact Or.inl (mul_comm ..)

def kernel (Z:Vec p→Vec k) (v:ℝ≥0) (q:ℝ) (w:Vec p):=
  (jitterLaw k 1).real {y| Z w + √(v:ℝ) • y ∈ orthant (flatCut q)}

theorem kernel_meas (Z:Vec p→Vec k) (zm:Measurable Z) (v:ℝ≥0) (q:ℝ):
    Measurable (kernel Z v q):=by
  let N:=jitterLaw k 1
  letI:IsProbabilityMeasure N:=inferInstanceAs (IsProbabilityMeasure
    (Measure.pi fun _:Fin k=>gaussianReal 0 1))
  have m:MeasurableSet (perturbed Z v (orthant (flatCut q))):=
    ((zm.comp measurable_fst).add (measurable_snd.const_smul (√(v:ℝ))))
      (orthant_measurable (flatCut q))
  exact (measurable_measure_prodMk_left (ν:=N) m).ennreal_toReal

theorem kernel_bound (Z:Vec p→Vec k) (v:ℝ≥0) (q:ℝ) (w:Vec p):
    0≤kernel Z v q w ∧ kernel Z v q w≤1:=by
  letI:IsProbabilityMeasure (jitterLaw k 1):=inferInstanceAs (IsProbabilityMeasure
    (Measure.pi fun _:Fin k=>gaussianReal 0 1))
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

theorem band_outside (Z:Vec p→Vec k) {v:ℝ≥0} (vp:v≠0) {s t d:ℝ}
    (dn:0≤d) (td:|t-s|≤d) (w:Vec p) (out:w∉band Z s d):
    let E:={w|∀j,s≤Z w j}
    |kernel Z v t w - E.indicator (fun _=>1) w|≤noiseCost k v d:=by
  classical
  intro E
  let N:=jitterLaw k 1
  letI:IsProbabilityMeasure N:=inferInstanceAs (IsProbabilityMeasure
    (Measure.pi fun _:Fin k=>gaussianReal 0 1))
  let R:Set (Vec k):={y|∃j,d/√(v:ℝ)≤|y j|}
  let Q:Set (Vec k):={y|Z w + √(v:ℝ) • y ∈ orthant (flatCut t)}
  have rn:N.real R≤noiseCost k v d:=noise_mass vp dn
  have sp:=sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_of_ne_zero vp))
  have good(y:Vec k)(h:y∉R)(j:Fin k): |√(v:ℝ)*y j|<d:=by
    have f: |y j| < d/√(v:ℝ):=lt_of_not_ge (fun hh=>h ⟨j,hh⟩)
    rw [abs_mul,abs_of_pos sp,mul_comm]
    exact (lt_div_iff₀ sp).mp f
  obtain ⟨l,u⟩:=abs_le.mp td
  obtain ⟨kn,ko⟩:=kernel_bound Z v t w
  by_cases hi:w∈E
  · have hw:∀j,s+2*d≤Z w j:=by
      by_contra bad
      exact out ⟨fun j=>by linarith [show s≤Z w j from hi j],bad⟩
    have sub:(Set.univ:Set (Vec k))⊆Q∪R:=by
      intro y _
      by_cases yr:y∈R
      · exact Or.inr yr
      refine Or.inl fun j=>?_
      change t≤Z w j + √(v:ℝ)*y j
      linarith [(abs_lt.mp (good y yr j)).1,hw j]
    have hh:1≤kernel Z v t w+noiseCost k v d:=by
      simpa only [measureReal_univ_eq_one] using (measureReal_mono (μ:=N) sub).trans
        ((measureReal_union_le ..).trans (add_le_add le_rfl rn))
    rw [Set.indicator_of_mem hi,abs_of_nonpos (by linarith : kernel Z v t w-1≤0)]
    linarith
  · have sub:Q⊆R:=by
      intro y hy
      apply Classical.byContradiction
      intro yr
      refine out ⟨fun j=>?_,fun hh=>hi fun j=>by linarith [show s+2*d≤Z w j from hh j]⟩
      have hq:t≤Z w j + √(v:ℝ)*y j:=hy j
      linarith [(abs_lt.mp (good y yr j)).2]
    rw [Set.indicator_of_not_mem hi,sub_zero,abs_of_nonneg kn]
    exact (measureReal_mono sub).trans rn

end OrdinaryWildThreeHalves.EvenFit.Signed
