import MarkedCountBands
import OrderedEmpiricalLaw
open Filter MeasureTheory Finset Real
open scoped Topology BigOperators Classical
noncomputable section
namespace SelfNormalized.MarkedTableMass
open EmpiricalCalibration MarkedRoot MarkedNoise MarkedCountBands EmpiricalContamination
variable {n:ℕ}[NeZero n]
theorem one (S:Finset (Fin n))(j:ℕ):
 freq (fun r:Occupancy.Draw n=>(hits S r).card=j)=mass n S.card j:=by
 have h:=empirical_hit_count (r:=n) S j
 rw [EmpiricalTube.label_product,←integral_indicator_one ((Set.toFinite _).measurableSet),Occupancy.integral_resampling_eq_avg] at h
 convert h using 1
 unfold freq Occupancy.avg
 simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
 congr 1;apply sum_congr rfl;intro r _
 by_cases e:(hits S r).card=j <;> simp [Set.indicator,MarkedRoot.hits,hitRows] at e ⊢ <;> simp_all
theorem set (S:Finset (Fin n))(J:Finset ℕ):
 freq (fun r:Occupancy.Draw n=>(hits S r).card∈J)=∑j∈J,mass n S.card j:=by
 calc
  _=∑j∈J,freq (fun r:Occupancy.Draw n=>(hits S r).card=j):=by
    unfold freq;rw [←Finset.sum_div,Finset.sum_comm]
    congr 1;apply sum_congr rfl;intro r _
    let a:=(MarkedRoot.hits S r).card
    by_cases hj:a∈J
    · rw [Finset.sum_eq_single a]
      · simp [a] at hj; simp [hj,a]
      · intro b _ ne;simp [a] at ne;simp [Ne.symm ne]
      · exact fun h=>(h hj).elim
    · refine (if_neg hj).trans (sum_eq_zero ?_).symm
      intro j hj';apply if_neg
      intro e; exact hj ((show a=j from e).symm ▸ hj')
  _=_:=sum_congr rfl (fun j _=>one S j)
theorem subtract_bad {ι:Type*}[Fintype ι][Nonempty ι](P G E:ι→Prop)
 (h:∀i,P i→G i→E i):
 freq P-freq (fun i=>¬G i)≤freq E:=by
 rw [sub_le_iff_le_add];unfold freq;rw [←add_div,←sum_add_distrib]
 apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
 apply sum_le_sum;intro i _
 by_cases p:P i <;> by_cases g:G i <;> by_cases e:E i <;> simp_all
theorem complement {ι:Type*}[Fintype ι][Nonempty ι](P:ι→Prop):
 freq P+freq (fun i=>¬P i)=1:=by
 unfold freq;rw [←add_div,←sum_add_distrib]
 have eq(i:ι):(if P i then (1:ℝ) else 0)+(if ¬P i then 1 else 0)=1:=by by_cases h:P i <;> simp [h]
 have card:(Fintype.card ι:ℝ)≠0:=by positivity
 apply (div_eq_iff card).mpr
 rw [one_mul,←show (∑ _x:ι,(1:ℝ))=(Fintype.card ι:ℝ) by simp]
 apply sum_congr rfl;intro i _;by_cases h:P i <;> simp [h]
theorem lower (S:Finset (Fin n))(J:Finset ℕ)(g:Fin n→ℝ)(t:ℝ)(tp:0<t)(E:Occupancy.Draw n→Prop)
 (h:∀r,(hits S r).card∈J→good (resNoise g r) t→E r):
 (∑j∈J,mass n S.card j)-2*energy g/t≤freq E:=by
 rw [←set]
 exact (sub_le_sub_left (bad_fraction g tp) _).trans (subtract_bad _ _ E h)
end SelfNormalized.MarkedTableMass
#print axioms SelfNormalized.MarkedTableMass.lower
