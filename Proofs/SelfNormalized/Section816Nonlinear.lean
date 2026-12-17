import SelfNormalized.Section816Outer
open Real MeasureTheory ProbabilityTheory Set Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge
open DoubleWild Curvature TwoSided FineStrip
open SelfNormalized.Specification (projectedGap rectangleMass)
open SelfNormalized.WildCube (Data relaxed)
set_option maxHeartbeats 2000000

/-- The unshifted outer expansion, valid also at nonpositive levels. -/
theorem outer_stationary {M κ K η u γ:ℝ} (up:0<u) (r0:0≤γ) (r1:γ<1)
    (Mn:0≤M) (kp:0<κ) (Kp:0<K) (ep:0<η) (eu:η<1):
    ∃C S:ℝ,0<C ∧ 0<S ∧ ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → ProjCramer P S u γ (k+l) →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,η≤gaussianMaxCDF A s → gaussianMaxCDF A s≤1-η →
    OuterMovedExpansion P (k+l) s (fun _=>0) A (correction P (k+l) A)
      (C*relaxed (k+l) p) := by
  obtain ⟨C,S,cp,sp,base⟩:=deterministic_upper Mn kp Kp up r0 r1
  obtain ⟨F,fp,forward⟩:=hit_zero up r0 r1 Mn Kp ep eu
  obtain ⟨R,rp,back⟩:=reflected_small up r0 r1 Mn Kp ep
  refine ⟨C+4*(F+R),S,by positivity,sp,?_⟩
  intro k l p _ _ _ _ b₁ b₂ P A data cr fac s lo hi
  let N:=k+l
  let μ:=sample P N
  let X:Set (Rows N p):={x|∀j,column x j≤s}
  let Y:Set (Rows N p):={x|∀j,outerStat s (fun _=>0) x j≤s}
  have dat:=as_data data cr up
  have gap:=single_gap sp dat
  have ref:|μ.real X-gaussianMaxCDF A s-correction P N A s|≤C*relaxed N p :=
    base N p P A dat fac s
  have rate:1/(N:ℝ)≤logSize N p^3/N :=
    div_le_div_of_nonneg_right (one_le_pow₀ (logSize_ge_one N p)) (Nat.cast_nonneg N)
  have pay:=cubic_rate N p
  have fwd:=forward b₁ b₂ P A data gap fac lo hi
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
    have price:=back b₁ b₂ P A data gap fac (show s≤3 by linarith) lo
    exact (measureReal_mono inq).trans ((measureReal_union_le ..).trans
      (add_le_add le_rfl (price.trans (mul_le_mul_of_nonneg_left rate rp.le))))
  change |μ.real Y-gaussianMaxCDF A s-correction P N A s|≤(C+4*(F+R))*relaxed N p
  have qf:=mul_le_mul_of_nonneg_left pay fp.le
  have qr:=mul_le_mul_of_nonneg_left pay rp.le
  have rn:0≤logSize N p^3/N:=(by positivity:0≤1/(N:ℝ)).trans rate
  obtain ⟨refa,refb⟩:=abs_le.mp ref
  exact abs_le.mpr ⟨by linarith only [refa,gt,qr,qf,mul_nonneg fp.le rn],
    by linarith only [refb,lt,qr,qf,mul_nonneg rp.le rn]⟩
end OrdinaryWildThreeHalves.Section811.Bridge
