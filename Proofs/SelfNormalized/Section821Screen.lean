import SelfNormalized.Section821Safety
import SelfNormalized.Section821LipError
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {a G s η γ:ℝ} {H:Table p} {F:Matrix (Fin p) (Fin p) ℝ}

open SelfNormalized.WildCube (Parameters Data)
variable {ν:ProbabilityMeasure ℝ} {B c t Q z β:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.Experiments (maximum_le_iff)
variable {r l:ℝ}

open scoped Classical in
def watched (P:ProbabilityMeasure (Vec p)) (H:Table p) (a r c s:ℝ)
    (x:Rows n p) (j:Fin p):=
  if x∈hitBudget P H a r ∨ x∈omittedColumn c j then s else |column x j|+swing P H a x

theorem watched_meas (P:ProbabilityMeasure (Vec p)) (H:Table p) (a r c s:ℝ) (j:Fin p):
    Measurable (fun x:Rows n p=>watched P H a r c s x j):=by
  have m:Measurable (swing (n:=n) P H a):=by
    unfold swing
    simp only [contraction,gramDiff,Pi.sub_apply,raw,id_eq];fun_prop
  have e:MeasurableSet (hitBudget (n:=n) P H a r):=measurableSet_lt measurable_const
    (measurable_const.mul m.abs)
  exact Measurable.ite (e.union (omittedColumn_measurable c j))
    measurable_const ((show Measurable (fun x:Rows n p=>column x j) by unfold column;fun_prop).abs.add m)

def censored (P:ProbabilityMeasure (Vec p)) (H:Table p) (n:ℕ) (a r c s:ℝ):=
  maskCDF (sample P n) univ (watched P H a r c s) s

def lost (n p:ℕ) (s c:ℝ) :=
  observedOmitted (n:=n) (p:=p) c (fun _=>s) (fun _=>s)

theorem screen_cost [NeZero p] (P:ProbabilityMeasure (Vec p)) (n:ℕ) (H:Table p) (a r c s:ℝ):
    let E:=lost n p (s-r/rootDim p) c
    |censored P H n a r c s - shiftedCDF n P H a s|≤
      (sample P n).real (hitBudget P H a r)+(sample P n).real E+
      (sample (law (negs p) P) n).real E:=by
  intro E
  let X:={x:Rows n p|maximum .absolute x+swing P H a x≤s}
  let Y:={x:Rows n p|∀j∈(Finset.univ:Finset (Fin p)),watched P H a r c s x j≤s}
  let Z:=hitBudget (n:=n) P H a r
  let b:=negs p
  have pp:=root_pos p
  have xy:X⊆Y:=by
    intro x hx j _
    unfold watched
    split
    · exact le_rfl
    change maximum .absolute x+swing P H a x≤s at hx
    rw [←le_sub_iff_add_le,maximum_le_iff] at hx
    exact le_sub_iff_add_le.mp (hx j)
  have yx:Y⊆X ∪ ((Z∪E)∪rows b ⁻¹' E):=by
    intro x hy
    by_cases hz:x∈Z
    · exact Or.inr (Or.inl (Or.inl hz))
    by_cases hx:x∈X
    · exact Or.inl hx
    change ¬maximum .absolute x+swing P H a x≤s at hx
    rw [←le_sub_iff_add_le,maximum_le_iff] at hx
    push_neg at hx
    obtain ⟨j,hj⟩:=hx
    change s-swing P H a x< |column x j| at hj
    have om:x∈omittedColumn c j:=by
      by_contra h
      have e:=hy j (mem_univ j)
      rw [watched,if_neg (not_or.mpr ⟨hz,h⟩)] at e
      exact not_le.mpr hj (le_sub_iff_add_le.mpr e)
    have d:rootDim p*|swing P H a x|≤r:=not_lt.mp hz
    have dx: swing P H a x≤r/rootDim p:=(le_abs_self _).trans
      ((le_div_iff₀ pp).mpr ((mul_comm ..).le.trans d))
    have q:s-r/rootDim p≤|column x j|:=(sub_le_sub_left dx _).trans hj.le
    rcases le_total 0 (column x j) with pos|neg
    · rw [abs_of_nonneg pos] at q
      exact Or.inr (Or.inl (Or.inr ⟨j,om,(min_le_left ..).trans q⟩))
    · rw [abs_of_nonpos neg] at q
      have co:column (rows b x) j= -column x j:=by
        simp [column,rows,b,negs,reflect,pm,Finset.sum_neg_distrib,neg_div]
      exact Or.inr (Or.inr ⟨j,(omitted_iff _ _ _ _ _ _ _).mpr om,
        (min_le_left ..).trans (q.trans_eq co.symm)⟩)
  have pull:(sample P n).real (rows b ⁻¹' E)≤(sample (law b P) n).real E:=
    ENNReal.toReal_mono (measure_ne_top _ _) ((sample_law b P n).measure_preimage_le _)
  change |(sample P n).real Y-(sample P n).real X|≤_
  rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono xy)),sub_le_iff_le_add']
  exact (measureReal_mono yx).trans ((measureReal_union_le ..).trans
    (add_le_add le_rfl ((measureReal_union_le ..).trans (add_le_add (measureReal_union_le ..) pull))))

end OrdinaryWildThreeHalves.EvenFit.Moving
