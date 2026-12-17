import SelfNormalized.Section826TailUpper
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {a H : ℝ}

variable {X:Type*} [MeasurableSpace X] {μ:Measure X} [IsProbabilityMeasure μ]
  {Y:X→ℝ} {D:ℝ}

theorem mean_tail_third (ym:Measurable Y) (lp:MemLp Y 3 μ) (dp:0<D):
    ∃C:ℝ,0<C ∧ ∀n:ℕ,0<n →
    (Measure.pi (fun _:Fin n=>μ)).real
      {x|D≤|(∑i,Y (x i))/(n:ℝ)-(∫z,Y z ∂μ)|} ≤ C/(n:ℝ)^2:=by
  obtain ⟨C,cp,u⟩:=sum_upper_third ym lp dp
  obtain ⟨K,kp,l⟩:=sum_upper_third ym.neg lp.neg dp
  refine ⟨C+K,by positivity,?_⟩
  intro n hn
  have np:0<(n:ℝ):=by exact_mod_cast hn
  rw [add_div]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le ..).trans
    (add_le_add (u n hn) (l n hn)))
  intro x hx
  change D≤|(∑i,Y (x i))/(n:ℝ)-(∫z,Y z ∂μ)| at hx
  rcases le_abs.mp hx with z|z
  · left
    change (n:ℝ)*((∫z,Y z ∂μ)+D)≤∑i,Y (x i)
    rw [mul_comm]
    exact (le_div_iff₀ np).mp (by linarith only [z])
  right
  change (n:ℝ)*((∫z,-Y z ∂μ)+D)≤∑i,-Y (x i)
  rw [integral_neg,Finset.sum_neg_distrib,mul_comm,←le_div_iff₀ np,neg_div]
  linarith only [z]

open SelfNormalized.Specification (momentBound correl)

theorem product_L3 (P:RowLaw p) {M:ℝ} (hm:momentBound P 6 M) (i j:Fin p):
    MemLp (fun x=>x i*x j) 3 (P:Measure (Fin p→ℝ)):=by
  have v(l:Fin p):MemLp (fun x=>x l) 6 (P:Measure (Fin p→ℝ)):=by
    refine (integrable_norm_rpow_iff (measurable_pi_apply l).aestronglyMeasurable
      (by norm_num) (by norm_num)).mp ?_
    simpa [Real.norm_eq_abs] using (hm l).1
  haveI:ENNReal.HolderTriple 6 6 3:=by
    constructor
    apply ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness) |>.mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  exact (v j).mul (v i)

#print axioms mean_tail_third
#print axioms product_L3

end SelfNormalized.TwoRunBounds
end
