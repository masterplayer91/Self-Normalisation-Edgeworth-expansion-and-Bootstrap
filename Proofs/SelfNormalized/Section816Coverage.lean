import SelfNormalized.Section816Calibration
open Real MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge
open DoubleWild
open SelfNormalized.WildCube (relaxed)
open SelfNormalized.Specification (rectangleMass)
set_option maxHeartbeats 2200000

private theorem gained_minus_lost {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {A B : Set Ω}
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    μ.real A - μ.real B = μ.real (A \ B) - μ.real (B \ A) := by
  have h1 : A = (A \ B) ∪ (A ∩ B) := by ext; simp
  have h2 : B = (B \ A) ∪ (A ∩ B) := by ext; simp; tauto
  have d1 : Disjoint (A \ B) (A ∩ B) :=
    Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.2
  have d2 : Disjoint (B \ A) (A ∩ B) :=
    Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.1
  have e1 := (congrArg μ.real h1).trans (measureReal_union d1 (ha.inter hb))
  have e2 := (congrArg μ.real h2).trans (measureReal_union d2 (ha.inter hb))
  linarith


variable {n p:ℕ} [NeZero p]

/-- Gain minus loss relative to a deterministic one-sided comparison event. -/
def changeMass (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ)
    (η a:ℝ) (E:Set (Rows n p)) :=
  (sample P n).real (doubleTest ν η a \ E) - (sample P n).real (E \ doubleTest ν η a)

/-- An expansion for the actual calibrated acceptance probability. It
includes the signed crossings. Nothing about their size is assumed. -/
theorem actual_double_expansion {M κ K η u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1)
    (Mn:0≤M) (kp:0<κ) (Kp:0<K) (ep:0<η) (eu:η<1):
    ∃C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ) [NeZero n] [NeZero p]
    (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ)
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → ProjCramer P S u γ n →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀a∈Icc η (1-η),
    let s:=quantile (gaussianMaxCDF A) a
    |doubleCoverage (n:=n) P ν η a - a -
        (correction P n A s + changeMass P ν η a {x:Rows n p|score x≤s})|≤
      C*relaxed n p:=by
  obtain ⟨C,S,cp,sp,base⟩:=deterministic_upper Mn kp Kp up r0 r1
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ P ν A data cr fac a ha s
  have eq:gaussianMaxCDF A s=a:=gaussian_quantile_exact P A data fac
    (ep.trans_le ha.1) (ha.2.trans_lt (by linarith))
  have b:=base n p P A (as_data data cr up) fac s
  let E:={x:Rows n p|score x≤s}
  have me:MeasurableSet E:=measurableSet_le score_measurable measurable_const
  have diff:=gained_minus_lost (sample P n) (double_test_meas ν a ep eu) me
  change doubleCoverage (n:=n) P ν η a - (sample P n).real E = changeMass P ν η a E at diff
  have hE:(sample P n).real E=rectangleMass P n (upper p s):=by
    have t:E={x:Rows n p|∀j,column x j≤s}:=Set.ext fun x=>outer_col_iff x s
    rw [t];rfl
  rw [eq] at b
  change |doubleCoverage (n:=n) P ν η a - a - (correction P n A s + changeMass P ν η a E)|≤_
  rw [←diff,hE,show ∀d r:ℝ,d-a-(correction P n A s+(d-r))=r-a-correction P n A s from fun _ _=>by ring]
  exact b

/-- Tangent comparison using the relative face estimate from the single
wild calculation, without a sign restriction on the Gaussian radius. -/
theorem actual_double_tangent {M κ K η u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1)
    (Mn:0≤M) (kp:0<κ) (Kp:0<K) (ep:0<η) (eu:η<1):
    ∃C S:ℝ,0<C ∧ 0<S ∧ ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ)
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → ProjCramer P S u γ (k+l) →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀a∈Icc η (1-η),
    let s:=quantile (gaussianMaxCDF A) a
    |doubleCoverage (n:=k+l) P ν η a - a -
        (correction P (k+l) A s + changeMass P ν η a
          {x:Rows (k+l) p|∀j,tangentColumn s j x≤s})|≤C*relaxed (k+l) p:=by
  obtain ⟨C,S,cp,sp,base⟩:=outer_stationary up r0 r1 Mn kp Kp ep eu
  refine ⟨C,S,cp,sp,?_⟩
  intro k l p _ _ _ _ bk bl P ν A data cr fac a ha s
  have eq:gaussianMaxCDF A s=a:=gaussian_quantile_exact P A data fac
    (ep.trans_le ha.1) (ha.2.trans_lt (by linarith))
  have cent:gaussianMaxCDF A s∈Icc η (1-η):=by rw [eq];exact ha
  have b:=base bk bl P A data cr fac s cent.1 cent.2
  unfold OuterMovedExpansion at b
  simp only [outer_identity,eq] at b
  let E:={x:Rows (k+l) p|∀j,tangentColumn s j x≤s}
  have me:MeasurableSet E:=by
    unfold E
    rw [setOf_forall]
    refine MeasurableSet.iInter fun j=>measurableSet_le ?_ measurable_const
    unfold tangentColumn coordinateEmpiricalSquare;fun_prop
  have diff:=gained_minus_lost (sample P (k+l)) (double_test_meas ν a ep eu) me
  change doubleCoverage (n:=k+l) P ν η a - (sample P (k+l)).real E = changeMass P ν η a E at diff
  change |doubleCoverage (n:=k+l) P ν η a - a - (correction P (k+l) A s + changeMass P ν η a E)|≤_
  rw [←diff,show ∀d r:ℝ,d-a-(correction P (k+l) A s+(d-r))=r-a-correction P (k+l) A s from fun _ _=>by ring]
  exact b

end OrdinaryWildThreeHalves.Section811.Bridge
