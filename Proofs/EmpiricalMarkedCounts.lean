import ActualOneMarkCoverage
import EmpiricalTwoBands
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators Classical ENNReal
noncomputable section
namespace SelfNormalized.EmpiricalContamination
variable {Ω:Type*} [MeasurableSpace Ω]
def hitRows {n:ℕ}(S:Set Ω)(z:Fin n→Ω):Finset (Fin n):=univ.filter (fun i=>z i∈S)

theorem hitRows_cylinder {n:ℕ}(μ:Measure Ω)[IsProbabilityMeasure μ](S:Set Ω)(sm:MeasurableSet S)(U:Finset (Fin n)):
    let E:={z:Fin n→Ω|hitRows S z=U}
    MeasurableSet E ∧ (Measure.pi (fun _:Fin n=>μ)).real E=(μ.real S)^U.card*(1-μ.real S)^(n-U.card):=by
  intro E
  let L:=fun i:Fin n=>if i∈U then S else Sᶜ
  have eq:E=Set.univ.pi L:=by
    ext z;change hitRows S z=U ↔ z∈Set.univ.pi L
    rw [mem_univ_pi];constructor
    · intro h i
      have q:z i∈S↔i∈U:=by rw [←h];simp [hitRows]
      by_cases hi:i∈U <;> simp [L,hi,q,hi]
    · intro h;ext i;simp only [hitRows,Finset.mem_filter,Finset.mem_univ,true_and]
      by_cases hi:i∈U <;> simpa [L,hi] using h i
  rw [eq];constructor
  · apply MeasurableSet.univ_pi;intro i;dsimp only [L];split
    · exact sm
    · exact sm.compl
  · rw [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
    have e (i:Fin n):(μ (L i)).toReal=if i∈U then μ.real S else 1-μ.real S:=by
      by_cases hi:i∈U
      · simp only [L,hi,if_true,measureReal_def]
      · simp only [L,hi,if_false,←measureReal_def,measureReal_compl sm,measureReal_univ_eq_one]
    rw [prod_congr rfl (fun i _=>e i)]
    simp [prod_ite,Finset.filter_not,Finset.card_sdiff (Finset.subset_univ U)]

theorem iid_hit_count {n:ℕ}(μ:Measure Ω)[IsProbabilityMeasure μ](S:Set Ω)(sm:MeasurableSet S)(k:ℕ):
    (Measure.pi (fun _:Fin n=>μ)).real {z:Fin n→Ω|(hitRows S z).card=k}=
      (n.choose k:ℝ)*(μ.real S)^k*(1-μ.real S)^(n-k):=by
  let E:=fun U:Finset (Fin n)=>{z:Fin n→Ω|hitRows S z=U}
  let f:Finset (Finset (Fin n)):=Finset.univ.powersetCard k
  have eq:{z:Fin n→Ω|(hitRows S z).card=k}=⋃U∈f,E U:=by
    ext z;simp only [mem_setOf_eq,mem_iUnion,exists_prop,E]
    constructor
    · intro h;exact ⟨hitRows S z,Finset.mem_powersetCard.mpr ⟨subset_univ _,h⟩,rfl⟩
    · rintro ⟨U,h,rfl⟩;exact (Finset.mem_powersetCard.mp h).2
  have dis:PairwiseDisjoint (↑f:Set (Finset (Fin n))) E:=by
    intro u _ v _ ne;apply Set.disjoint_left.mpr;intro z hu hv
    exact ne (hu.symm.trans hv)
  rw [eq,measureReal_biUnion_finset dis (fun U _=>(hitRows_cylinder μ S sm U).1)]
  calc (∑U∈f,(Measure.pi (fun _:Fin n=>μ)).real (E U))=∑_U∈f,(μ.real S)^k*(1-μ.real S)^(n-k):=by
        apply sum_congr rfl;intro U h;rw [(hitRows_cylinder μ S sm U).2,(Finset.mem_powersetCard.mp h).2]
       _ = _:=by simp [f,mul_assoc]

/-- Conditional probability of drawing exactly k marked parents. This is
an exact finite empirical-resampling count, also at the inner level when
the marked set is held fixed conditional on the outer draw. -/
theorem empirical_hit_count {n r:ℕ}[NeZero n](S:Finset (Fin n))(k:ℕ):
    (Measure.pi (fun _:Fin r=>EmpiricalTwoBands.indexLaw n)).real
      {z:Fin r→Fin n|(hitRows (S:Set (Fin n)) z).card=k}=
      (r.choose k:ℝ)*(S.card/(n:ℝ))^k*(1-S.card/(n:ℝ))^(r-k):=by
  have ms:MeasurableSet (S:Set (Fin n)):=S.finite_toSet.measurableSet
  rw [iid_hit_count _ _ ms]
  have q:(EmpiricalTwoBands.indexLaw n).real (S:Set (Fin n))=S.card/(n:ℝ):=by
    rw [measureReal_def,EmpiricalTwoBands.indexLaw,PMF.toMeasure_uniformOfFintype_apply _ ms]
    simp
  rw [q]
end SelfNormalized.EmpiricalContamination
#print axioms SelfNormalized.EmpiricalContamination.empirical_hit_count
