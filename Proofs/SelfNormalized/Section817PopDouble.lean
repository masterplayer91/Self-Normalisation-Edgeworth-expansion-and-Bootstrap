import SelfNormalized.Section817PopCore
open Real MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge
open DoubleWild Curvature TwoSided FineStrip
open SelfNormalized.Specification (ell)
open SelfNormalized.WildCube (relaxed)
open SelfNormalized.Specification (rectangleMass)
set_option maxHeartbeats 2200000

private theorem crossing_identity_pop {Ω : Type*} [MeasurableSpace Ω]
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


theorem ell_to_D (n p : ℕ) [NeZero n] [NeZero p] :
    (ell p)^3/n ≤ logSize n p ^ 3/n := by
  have a:=log_nonneg (by exact_mod_cast NeZero.pos n:1≤(n:ℝ))
  have b:=log_nonneg (by exact_mod_cast NeZero.pos p:1≤(p:ℝ))
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀
    (by unfold ell;linarith) (by unfold ell logSize;linarith) _) (Nat.cast_nonneg _)

/-- An expansion for the actual calibrated acceptance probability. It
includes the signed crossings. Nothing about their size is assumed. -/
theorem actual_double_logfree {M U κ K η u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1)
     (kp:0<κ) (Kp:0<K) (ep:0<η) (eu:η<1):
    ∃C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ) [NeZero n] [NeZero p]
    (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ)
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass6 P M κ K U → ProjCramer P S u γ n →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀a∈Icc η (1-η),
    let s:=quantile (gaussianMaxCDF A) a
    |doubleCoverage (n:=n) P ν η a - a -
        (correction P n A s + changeMass P ν η a {x:Rows n p|score x≤s})|≤
      C*((ell p)^3/n):=by
  obtain ⟨C,S,cp,sp,base⟩:=deterministic_upper_six (M:=M) (U:=U) kp Kp up r0 r1
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ P ν A data cr fac a ha s
  have eq:gaussianMaxCDF A s=a:=gaussian_quantile_exact P A data.1 fac
    (ep.trans_le ha.1) (ha.2.trans_lt (by linarith))
  have b:=base n p P A data cr fac s
  let E:={x:Rows n p|score x≤s}
  have me:MeasurableSet E:=measurableSet_le score_measurable measurable_const
  have diff:=crossing_identity_pop (sample P n) (double_test_meas ν a ep eu) me
  change doubleCoverage (n:=n) P ν η a - (sample P n).real E = changeMass P ν η a E at diff
  have hE:(sample P n).real E=rectangleMass P n (upper p s):=by
    have t:E={x:Rows n p|∀j,column x j≤s}:=Set.ext fun x=>outer_col_iff x s
    rw [t];rfl
  rw [eq] at b
  change |doubleCoverage (n:=n) P ν η a - a - (correction P n A s + changeMass P ν η a E)|≤_
  rw [←diff,hE,show ∀d r:ℝ,d-a-(correction P n A s+(d-r))=r-a-correction P n A s from fun _ _=>by ring]
  exact b

/-- The unshifted outer expansion, valid also at nonpositive levels. -/
theorem outer_stationary_cubic {M U κ K η u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1)
    (Mn:0≤M) (kp:0<κ) (Kp:0<K) (ep:0<η) (eu:η<1):
    ∃C S:ℝ,0<C ∧ 0<S ∧ ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass6 P M κ K U → ProjCramer P S u γ (k+l) →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,η≤gaussianMaxCDF A s → gaussianMaxCDF A s≤1-η →
    OuterMovedExpansion P (k+l) s (fun _=>0) A (correction P (k+l) A)
      (C*(logSize (k+l) p^3/((k+l:ℕ):ℝ))) := by
  obtain ⟨C,S,cp,sp,base⟩:=deterministic_upper_six (M:=M) (U:=U) kp Kp up r0 r1
  obtain ⟨F,fp,forward⟩:=hit_zero up r0 r1 Mn Kp ep eu
  obtain ⟨R,rp,back⟩:=reflected_small up r0 r1 Mn Kp ep
  refine ⟨C+(F+R),S,by positivity,sp,?_⟩
  intro k l p _ _ _ _ b₁ b₂ P A data cr fac s lo hi
  let N:=k+l
  let μ:=sample P N
  let X:Set (Rows N p):={x|∀j,column x j≤s}
  let Y:Set (Rows N p):={x|∀j,outerStat s (fun _=>0) x j≤s}
  have dat:=as_data data.1 cr up
  have gap:=single_gap sp dat
  have ref:|μ.real X-gaussianMaxCDF A s-correction P N A s|≤C*(logSize N p^3/N) :=
    (base N p P A data cr fac s).trans (mul_le_mul_of_nonneg_left (ell_to_D N p) cp.le)
  have rate:1/(N:ℝ)≤logSize N p^3/N :=
    div_le_div_of_nonneg_right (one_le_pow₀ (logSize_ge_one N p)) (Nat.cast_nonneg N)

  have fwd:=forward b₁ b₂ P A data.1 gap fac lo hi
  rw [rate_sq] at fwd
  have sub:Y⊆ X ∪ {x|Hit x s 0}:=by
    intro x y
    by_cases h:x∈X
    · exact Or.inl h
    right
    change ¬∀j,column x j≤s at h
    push_neg at h
    obtain ⟨j,hj⟩:=h
    refine ⟨j,sub_nonpos.mpr hj.le,?_⟩
    rw [add_zero,←outer_identity]
    exact y j
  have lt:μ.real Y≤μ.real X+F*(logSize N p^3/N):=
    (measureReal_mono sub).trans ((measureReal_union_le ..).trans (add_le_add le_rfl fwd))
  have gt:μ.real X≤μ.real Y+R*(logSize N p^3/N):=by
    by_cases sn:0≤s
    · apply le_trans (measureReal_mono (show X⊆Y from ?_)) (le_add_of_nonneg_right
        (mul_nonneg rp.le ((by positivity:0≤1/(N:ℝ)).trans rate)))
      intro x hx j
      rw [outer_identity]
      exact ((column_tangent_exact x j s (Or.inl sn)).mp (hx j)).trans (sub_le_self _ (by positivity))
    have inq:X⊆ Y ∪ {x|Hit (rows (negs p) x) (-s) 0}:=by
      intro x hx
      by_cases h:x∈Y
      · exact Or.inl h
      right
      change ¬∀j,outerStat s (fun _=>0) x j≤s at h
      push_neg at h
      obtain ⟨j,hj⟩:=h
      rw [outer_identity] at hj
      exact reflected_hit x s j (hx j) hj
    have price:=back b₁ b₂ P A data.1 gap fac (show s≤3 by linarith) lo
    exact (measureReal_mono inq).trans ((measureReal_union_le ..).trans
      (add_le_add le_rfl (price.trans (mul_le_mul_of_nonneg_left rate rp.le))))
  change |μ.real Y-gaussianMaxCDF A s-correction P N A s|≤(C+(F+R))*(logSize N p^3/N)
  have rn:0≤logSize N p^3/N:=(by positivity:0≤1/(N:ℝ)).trans rate
  obtain ⟨refa,refb⟩:=abs_le.mp ref
  exact abs_le.mpr ⟨by linarith only [refa,gt,mul_nonneg fp.le rn],
    by linarith only [refb,lt,mul_nonneg rp.le rn]⟩

/-- Tangent comparison using the relative face estimate from the single
wild calculation, without a sign restriction on the Gaussian radius. -/
theorem actual_double_tangent_cubic {M U κ K η u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1)
    (Mn:0≤M) (kp:0<κ) (Kp:0<K) (ep:0<η) (eu:η<1):
    ∃C S:ℝ,0<C ∧ 0<S ∧ ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ)
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass6 P M κ K U → ProjCramer P S u γ (k+l) →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀a∈Icc η (1-η),
    let s:=quantile (gaussianMaxCDF A) a
    |doubleCoverage (n:=k+l) P ν η a - a -
        (correction P (k+l) A s + changeMass P ν η a
          {x:Rows (k+l) p|∀j,tangentColumn s j x≤s})|≤C*(logSize (k+l) p^3/((k+l:ℕ):ℝ)):=by
  obtain ⟨C,S,cp,sp,base⟩:=outer_stationary_cubic (U:=U) up r0 r1 Mn kp Kp ep eu
  refine ⟨C,S,cp,sp,?_⟩
  intro k l p _ _ _ _ bk bl P ν A data cr fac a ha s
  have eq:gaussianMaxCDF A s=a:=gaussian_quantile_exact P A data.1 fac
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
  have diff:=crossing_identity_pop (sample P (k+l)) (double_test_meas ν a ep eu) me
  change doubleCoverage (n:=k+l) P ν η a - (sample P (k+l)).real E = changeMass P ν η a E at diff
  change |doubleCoverage (n:=k+l) P ν η a - a - (correction P (k+l) A s + changeMass P ν η a E)|≤_
  rw [←diff,show ∀d r:ℝ,d-a-(correction P (k+l) A s+(d-r))=r-a-correction P (k+l) A s from fun _ _=>by ring]
  exact b

end OrdinaryWildThreeHalves.Section811.Bridge
