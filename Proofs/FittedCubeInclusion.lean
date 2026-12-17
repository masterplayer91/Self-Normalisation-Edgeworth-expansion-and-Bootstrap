import PairedPrimitiveOrthants
open MeasureTheory Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open RectangleSieve

def signValue (b:Bool):ℝ:=if b then 1 else -1

def violationPattern {Ω p}(U G:Ω→Fin p→ℝ)(x:Ω):Finset (Fin p):=
  Finset.univ.filter (fun j=>G x j< |U x j| )

theorem pattern_measurable {Ω p}[MeasurableSpace Ω](U G:Ω→Fin p→ℝ)
    (um:Measurable U)(gm:Measurable G)(S:Finset (Fin p)):
    MeasurableSet (violationPattern U G ⁻¹' {S}):=by
  classical
  have me(j:Fin p):MeasurableSet {x|G x j< |U x j| }:=measurableSet_lt ((measurable_pi_apply j).comp gm) ((measurable_pi_apply j).comp um).abs
  have id:violationPattern U G ⁻¹' {S}=⋂j:Fin p,if j∈S then {x|G x j< |U x j| } else {x|G x j< |U x j| }ᶜ:=by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iInter]
    rw [Finset.ext_iff];apply forall_congr';intro j
    simp only [violationPattern,mem_filter,mem_univ,true_and]
    by_cases h:j∈S <;> simp [h]
  rw [id];exact MeasurableSet.iInter (fun j=>by split_ifs <;> first | exact me j | exact (me j).compl)

def signHit {Ω p}(U G:Ω→Fin p→ℝ)(J:Finset (Fin p))(e:J→Bool):Set Ω:=
  {x|∀j:J,G x j<signValue (e j)*U x j}

theorem signed_hit_sum {Ω p}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (U G:Ω→Fin p→ℝ)(um:Measurable U)(gm:Measurable G)(gp:∀x j,0≤G x j)(J:Finset (Fin p)):
    μ.real {x|J⊆violationPattern U G x} = ∑e:J→Bool,μ.real (signHit U G J e):=by
  classical
  have eq:{x|J⊆violationPattern U G x}=⋃e:J→Bool,signHit U G J e:=by
    ext x
    constructor
    · intro hx;apply Set.mem_iUnion.mpr
      refine ⟨fun j=>decide (0≤U x j),?_⟩
      intro j;have a:G x j< |U x j| :=by simpa [violationPattern] using hx j.2
      by_cases hv:0≤U x j
      · simpa [signValue,hv,abs_of_nonneg hv] using a
      · simpa [signValue,hv,abs_of_neg (lt_of_not_ge hv)] using a
    · intro hx;obtain ⟨s,hx⟩:=Set.mem_iUnion.mp hx
      intro j hj
      have b:=hx (⟨j,hj⟩:J)
      simp only [violationPattern,Finset.mem_filter,mem_univ,true_and];dsimp only at b
      cases eq:s ⟨j,hj⟩ <;> simp [eq,signValue] at b
      · exact ⟨Finset.mem_univ _,b.trans_le (neg_le_abs _)⟩
      · exact ⟨Finset.mem_univ _,b.trans_le (le_abs_self _)⟩
  have ms(e:J→Bool):MeasurableSet (signHit U G J e):=by
    unfold signHit;rw [Set.setOf_forall];exact MeasurableSet.iInter (fun j=>measurableSet_lt ((measurable_pi_apply _).comp gm) (measurable_const.mul ((measurable_pi_apply _).comp um)))
  have dis:Pairwise (Function.onFun Disjoint (signHit U G J)):=by
    intro a b ne;apply Set.disjoint_left.mpr;intro x xa xb
    have ex:∃j,a j≠b j:=by
      by_contra h
      push_neg at h
      exact ne (funext h)
    obtain ⟨j,m⟩:=ex
    have i:=xa j;have l:=xb j
    have u:=gp x j
    cases e:a j <;> cases f:b j <;> simp [e,f,signValue] at i l m <;> linarith
  rw [eq,measureReal_iUnion_fintype dis ms]

def flipSign {J:Type*}(s:J→Bool):J→Bool:=fun j=>!(s j)

theorem pair_sum {J:Type*}[Fintype J][DecidableEq J](f:(J→Bool)→ℝ):
    ∑s,f s = ∑s,(f s+f (flipSign s))/2:=by
  classical
  let e:(J→Bool)≃(J→Bool):=⟨flipSign,flipSign,(fun s=>by funext i;simp [flipSign]),(fun s=>by funext i;simp [flipSign])⟩
  have eq: (∑s,f (flipSign s)) = ∑s,f s:=e.sum_comp f
  rw [←Finset.sum_div,Finset.sum_add_distrib,eq];ring

/-- The nonlinear cube can be random and fitted on the same experiment.
Only the *average* of opposite signed subfaces is approximated. No bound
on a single unpaired subface or symmetry of the sample law is needed. -/
theorem fitted_cube_synthesis {Ω Λ p}[MeasurableSpace Ω][MeasurableSpace Λ]
    (μ:Measure Ω)(ν:Measure Λ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (U G:Ω→Fin p→ℝ)(V T:Λ→Fin p→ℝ)(um:Measurable U)(gm:Measurable G)(vm:Measurable V)(tm:Measurable T)
    (gp:∀x j,0≤G x j)(tp:∀x j,0≤T x j){β:ℝ}(bp:0≤β)
    (absorb:∀J:Finset (Fin p),∀e:J→Bool,
      |(μ.real (signHit U G J e)+μ.real (signHit U G J (flipSign e)))/2-
        (ν.real (signHit V T J e)+ν.real (signHit V T J (flipSign e)))/2|≤β):
    |μ.real {x|∀j,|U x j|≤G x j}-ν.real {x|∀j,|V x j|≤T x j}|≤
      (∑i∈Finset.range (p+1),∑J∈(Finset.univ:Finset (Fin p)).powersetCard i,(Fintype.card (J→Bool):ℝ))*β:=by
  classical
  let S:=violationPattern U G;let R:=violationPattern V T
  have a:=full_projection_to_rectangle (atoms μ S) (atoms ν R)
  have u:atoms μ S ∅=μ.real {x|∀j,|U x j|≤G x j}:=by
    unfold atoms;congr 1;ext x;simp [S,violationPattern,Finset.filter_eq_empty_iff]
  have v:atoms ν R ∅=ν.real {x|∀j,|V x j|≤T x j}:=by
    unfold atoms;congr 1;ext x;simp [R,violationPattern,Finset.filter_eq_empty_iff]
  rw [u,v] at a;apply a.trans;rw [Finset.sum_mul];apply sum_le_sum;intro i _
  rw [Finset.sum_mul];apply sum_le_sum;intro J _
  have e1:=atoms_intersection μ S (pattern_measurable U G um gm) J
  have e2:=atoms_intersection ν R (pattern_measurable V T vm tm) J
  rw [e1,e2,signed_hit_sum μ U G um gm gp J,signed_hit_sum ν V T vm tm tp J,
    pair_sum (fun e=>μ.real (signHit U G J e)),pair_sum (fun e=>ν.real (signHit V T J e)),←Finset.sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans;exact (sum_le_sum (fun e _=>absorb J e)).trans_eq (by simp)
#print axioms fitted_cube_synthesis
end SelfNormalized.EmpiricalCube
