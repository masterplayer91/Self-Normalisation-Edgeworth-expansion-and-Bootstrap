import SelfNormalized.Section822AM
import SelfNormalized.Section822Both
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
variable {s H Y r K E c W B a:ℝ} {A':Matrix (Fin p) (Fin p) ℝ}
variable [NeZero n] [NeZero p]

open SelfNormalized.WildCube (curve Parameters Data signedError)
variable {C z η:ℝ} {ν:ProbabilityMeasure ℝ} {β γ:ℝ}
variable {F:Table p} {G T d:ℝ}

theorem restore (P:ProbabilityMeasure (Vec p)) (n:ℕ) [NeZero n] (F:Table p) (a d c s T:ℝ)
    (dp:0<d) (ds:d/rootDim p ≤ s) :
    let E:=Moving.lost n p (s-d/rootDim p) c
    let f:=Moving.marks n F P a
    |maskCDF (sample P n) univ (modulus (mark f (height n p c) T s)) s -
      (sample P n).real {x|∀j,Moving.linearTest P F a s x j≤s}|≤
      (sample P n).real (unsafeRow n f T)+(sample P n).real (Moving.hitBudget P F a (d/2))+
      (sample P n).real E+(sample (law (negs p) P) n).real E:=by
  intro E f
  let X:={x:Rows n p|∀j,Moving.linearTest P F a s x j≤s}
  let Y:={x:Rows n p|∀j∈(Finset.univ:Finset (Fin p)),|mark f (height n p c) T s x j|≤s}
  let Z:=unsafeRow n f T ∪ Moving.hitBudget (n:=n) P F a (d/2)
  let b:=negs p
  have pp:=root_pos p
  have dn:0≤d/rootDim p:=by positivity
  have sn:=dn.trans ds
  have xy:X⊆Y:=by
    intro x hx j _
    exact le_of_not_gt fun h=> not_le.mpr ((both P F a _ T sn x j).mp h).2 (hx j)
  have yx:Y⊆X ∪ ((Z∪E)∪rows b ⁻¹' E):=by
    intro x hy
    by_cases hz:x∈Z
    · exact Or.inr (Or.inl (Or.inl hz))
    by_cases hx:x∈X
    · exact Or.inl hx
    change ¬∀j,Moving.linearTest P F a s x j≤s at hx
    push_neg at hx
    obtain ⟨j,hj⟩:=hx
    have z:rootDim p*|Moving.swing P F a x|≤d/2:=not_lt.mp (not_or.mp hz).2
    have dx: Moving.swing P F a x≤d/rootDim p/2 :=by
      rw [div_right_comm]
      exact (le_abs_self _).trans ((le_div_iff₀ pp).mpr ((mul_comm ..).le.trans z))
    have q:=tangent_hit P F a x j dn ds hj dx
    have om:x∈omittedColumn c j:=by
      by_contra neg
      refine not_le.mpr ((both P F a _ T sn x j).mpr ⟨?_,hj⟩) (hy j (mem_univ _))
      refine ⟨fun i=>by_contra (fun hi=> (not_or.mp hz).1 ⟨i,hi⟩),?_,retained neg⟩
      rw [marks_motion]
      exact dx.trans (by gcongr)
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
    (add_le_add le_rfl ((measureReal_union_le ..).trans (add_le_add ((measureReal_union_le ..).trans (add_le_add (measureReal_union_le ..) le_rfl)) pull))))


end OrdinaryWildThreeHalves.EvenFit.Signed
