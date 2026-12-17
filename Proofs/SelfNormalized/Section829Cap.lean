import SelfNormalized.Section829MarkCosts
import SelfNormalized.Section829MarkSlots
import SelfNormalized.Section829Transform

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)
open SelfNormalized.CubeDensityChart
set_option maxHeartbeats 1500000
variable {n p m k i : ℕ} {b ρ c M a t u s U B L d r H T η V κ D F A J : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n]
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ} {d₀:Rows n p}

open SelfNormalized.Specification (liftIndices)

omit [NeZero p] in
theorem nonlin_cap {x:Rows n p} (size:sixthWidth x≤1+(p:ℝ)*8)
    (large:1+(p:ℝ)*8≤n):‖nonlin x‖≤(n:ℝ)^16:=by
  have nn:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have np:=zero_lt_one.trans_le nn
  have b(i:Fin n)(j:Fin p):|x i j|≤(n:ℝ)^4:=by
    have e:(x i j)^6≤∑i,∑j,(x i j)^6:=
      (Finset.single_le_sum (f:=fun j=>(x i j)^6) (fun _ _=>by positivity)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f:=fun i=>∑j,(x i j)^6)
          (fun _ _=>by positivity) (Finset.mem_univ i))
    have k:((∑i,∑j,(x i j)^6)/(n:ℝ)^3)≤n:=
      (le_add_of_nonneg_left (by positivity:0≤1/(n:ℝ)^2)).trans (size.trans large)
    have v:|x i j|^6≤(n:ℝ)^4:=by
      rw [(show Even 6 by decide).pow_abs]
      exact e.trans (((div_le_iff₀ (by positivity)).mp k).trans_eq (by ring))
    rcases le_total |x i j| 1 with a|a
    · exact a.trans (one_le_pow₀ nn)
    exact (le_self_pow₀ a (by decide:6≠0)).trans v
  have bound(i:Fin n)(j:Fin (liftDim p 4)):|rawFeature p 4 j (x i)|≤(n:ℝ)^16:=by
    have a:exponentAt p 4 j∈liftIndices p 4:=((liftIndices p 4).equivFin.symm j).2
    have e:(∑l,(exponentAt p 4 j l:ℕ))≤4:=(Finset.mem_filter.mp a).2.2
    rw [rawFeature,Finset.abs_prod]
    calc
      _ ≤ ∏l,((n:ℝ)^4)^(exponentAt p 4 j l:ℕ):=by
        refine Finset.prod_le_prod (fun _ _=>abs_nonneg _) ?_
        intro l _;rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (b i l) _
      _ ≤ ((n:ℝ)^4)^4:=by
        rw [Finset.prod_pow_eq_pow_sum]
        exact pow_le_pow_right₀ (one_le_pow₀ nn) e
      _ = _:=by ring
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [nonlin,Real.norm_eq_abs]
  split
  · rw [abs_zero];positivity
  rw [abs_div,abs_of_pos np,div_le_iff₀ np]
  have a:=(Finset.abs_sum_le_sum_abs (fun i=>rawFeature p 4 j (x i)) Finset.univ).trans
    (Finset.sum_le_sum (fun i _=>bound i j))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_comm (n:ℝ)] using a

theorem nonlin_off {x:Rows n p} (cor:Correlation (correl P) κ U) (kp:0<κ)
    (dp:0<D) (ds:4*D≤1/2) (sm:36*(p:ℝ)*(4*D)≤κ/2)
    (hd:d₀∉badScatter P n D) (cut:∀v,2*D<‖v‖→χ v=0)
    (large:1+(p:ℝ)*8≤n) (high:(n:ℝ)^16<‖nonlin x‖):χ (shift d₀ x)=0:=by
  apply cut
  by_contra! h
  have s:=MarkSafe.of_shift cor kp dp ds sm hd (show ‖shift d₀ x‖≤3*D by linarith)
  exact not_lt.mpr (nonlin_cap s.width large) high

#print axioms nonlin_off

end SelfNormalized.TwoRunBounds.Pop
end
