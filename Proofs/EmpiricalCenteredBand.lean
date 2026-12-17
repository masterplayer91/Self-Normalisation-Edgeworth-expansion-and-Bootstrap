import EmpiricalCenteredPhase
open MeasureTheory Real Finset MvPolynomial
open scoped BigOperators
noncomputable section
namespace SelfNormalized.PolynomialBandShift
open EmpiricalFrequency EmpiricalTwoBands

theorem frame_exists (p d:ℕ):∃ k:ℕ,Nonempty (Frame p k d):=by
  classical
  let S:={s:E p // s≠0 ∧ deg s≤d}
  have bd(s:S)(i:Fin p):s.val i≤d:=by
    by_cases z:s.val i=0
    · simp [z]
    · exact (Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finsupp.mem_support_iff.mpr z)).trans s.property.2
  let f:=fun (s:S) (i:Fin p)=>(⟨s.val i,Nat.lt_succ_of_le (bd s i)⟩:Fin (d+1))
  have fi:Function.Injective f:=by
    intro s t h
    apply Subtype.ext;ext i;exact congrArg Fin.val (congrFun h i)
  letI : Finite S:=Finite.of_injective f fi
  letI : Fintype S:=Fintype.ofFinite _
  let e:Fin (Fintype.card S)≃S:=(Fintype.equivFin S).symm
  refine ⟨_,⟨⟨fun i=>(e i).val,fun i j h=>e.injective (Subtype.ext h),fun i=>(e i).2.1,
    fun i=>(e i).2.2,?_⟩⟩⟩
  intro s hs hd
  let z:S:=⟨s,hs,hd⟩
  exact ⟨e.symm z,congrArg Subtype.val (e.apply_symm_apply z)⟩

theorem bounded_features {p k d}(F:Frame p k d)(K:ℝ):
    ∃U:ℝ,0≤U ∧ ∀x:V p,‖x‖≤K → ∀i,|features F i x|≤U:=by
  classical
  have entry(i):∃B:ℝ,∀ x:V p,‖x‖≤K → |features F i x|≤B:=by
    have cont:Continuous (features F i):=by
      unfold features
      simp only [eval_monomial,one_mul,Finsupp.prod];fun_prop
    obtain ⟨B,hB⟩:=(isCompact_closedBall (0:V p) K).bddAbove_image cont.abs.continuousOn
    exact ⟨B,fun x hx=>hB ⟨x,by simpa [Metric.mem_closedBall] using hx,rfl⟩⟩
  choose B hB using entry
  exact ⟨∑i,|B i|,sum_nonneg (fun _ _=>abs_nonneg _),fun x hx i=>(hB i x hx).trans ((le_abs_self _).trans
    (single_le_sum (fun s _=>abs_nonneg (B s)) (mem_univ i)))⟩

def band {k:ℕ}(b R:ℝ):Set (V k):={t|b≤‖t‖ ∧ ‖t‖≤R}

/-- All original and outer choices of the center in this ball are covered on
one and the same good set; the data-dependent empirical mean is allowed.
The bound is for a genuine (possibly discrete) bounded component. -/
theorem centered_two_level {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {p k d:ℕ}(F:Frame p k d)(Y:Ω→V p)(ym:Measurable Y)
    (K D b ρ e:ℝ)(bound:∀y,‖Y y‖≤K)(ep:0<e)(e1:e≤1):
    ∃C L:ℝ,1≤C ∧ 0<L ∧ ∀(n:ℕ)[NeZero n](R:ℝ),0≤R →
    (∀t∈band b R, ‖∫y,liftedPhase (features F) t (Y y) ∂μ‖≤ρ) →
    ∃ E:Set (Fin n→Ω), (Measure.pi (fun _:Fin n=>μ)).real E≤cost n k L R e ∧
    ∀x:Fin n→Ω,x∉E →
      (∀m:V p,‖m‖≤D → ∀t∈band (C*b) (R/C),
        ‖EmpiricalFrequency.average (liftedPhase (features F) t) (fun i=>Y (x i)+m)‖<ρ+3*e) ∧
      ∃E':Set (Fin n→Fin n),(Measure.pi (fun _:Fin n=>indexLaw n)).real E'≤cost n k L R e ∧
      ∀σ:Fin n→Fin n,σ∉E' → ∀m:V p,‖m‖≤D → ∀t∈band (C*b) (R/C),
        ‖EmpiricalFrequency.average (liftedPhase (features F) t) (fun i=>Y (x (σ i))+m)‖<(ρ+3*e)+3*e:=by
  obtain ⟨U,U0,ub⟩:=bounded_features F K
  obtain ⟨C,C1,move⟩:=bounded_distortion F D
  have Cp:0<C:=by linarith
  let L:=1+2*(k:ℝ)*U/e
  have Lp:0<L:=by dsimp [L];positivity
  have mesh:2*(k:ℝ)*U≤e*L:=by dsimp [L];field_simp; nlinarith
  refine ⟨C,L,C1,Lp,?_⟩
  intro n inst R R0 gap
  let v:=fun i y=>features F i (Y y)
  have vm(i):Measurable (v i):=by
    change Measurable ((features F i) ∘ Y)
    apply Measurable.comp _ ym
    unfold features;simp only [eval_monomial,one_mul,Finsupp.prod];fun_prop
  have box(t:V k)(ht:t∈band b R)(i):|t i|≤R:=(norm_le_pi_norm t i).trans ht.2
  have inside(m:V p)(hm:‖m‖≤D)(t:V k)(ht:t∈band (C*b) (R/C)):
      shiftFreq F m t∈band b R:=by
    have a:=move m hm t
    exact ⟨(le_of_mul_le_mul_left ((show C*b≤‖t‖ from ht.1).trans a.2) Cp),
      a.1.trans (by simpa only [mul_comm C] using (le_div_iff₀ Cp).mp ht.2)⟩
  obtain ⟨raw,child⟩:=two_level μ n k v vm U R L ρ e U0 R0 Lp ep e1 (fun i y=>ub _ (bound y) i) mesh (band b R) box gap
  refine ⟨bad v (band b R) (ρ+3*e),raw,?_⟩
  intro x hx
  constructor
  · intro m hm t ht
    rw [phase_recenter]
    apply lt_of_not_ge;intro h;exact hx ⟨_,inside m hm t ht,h⟩
  · refine ⟨_,child x hx,?_⟩
    intro σ good m hm t ht
    rw [phase_recenter]
    apply lt_of_not_ge;intro h;exact good ⟨_,inside m hm t ht,h⟩
end SelfNormalized.PolynomialBandShift
#print axioms SelfNormalized.PolynomialBandShift.centered_two_level
