import SelfNormalized.Section836Cells
import SelfNormalized.Section836Order
import SelfNormalized.Section836Weights
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
variable {ν : ProbabilityMeasure ℝ} {x y : Rows n p}
variable {P : (Fin n → ℝ) → ℝ} {z d : Fin p → ℝ}
variable {v e b a q c : ℝ} {F : Matrix (Fin p) (Fin p) ℝ}
variable {u : ℕ → ℝ} {f w : Finset (Fin p) → ℝ}
open WildCountSupport.Specification (correl)
variable {Q : ProbabilityMeasure (Fin p → ℝ)} {l : ℝ}

def summationCost (K η c L a : ℝ) := (genBudget K η c (2*a) + exp (1+2*a)) +
  10*(1+(paddedCost K η c L a+6))+genBudget K η c 2

/-- The pointwise inputs at the two boundaries use one signed correction.
The Gaussian part at t is inserted in the definition. -/
def IntersectionEstimate (ν : ProbabilityMeasure ℝ) (F : Matrix (Fin p) (Fin p) ℝ)
    (y : Rows n p) (P : (Fin n → ℝ) → ℝ) (z d : Fin p → ℝ)
    (m : ℕ) (l t L a v q : ℝ) : Prop :=
  let u := schedule L 10
  let I := ordinarySet u d
  let W := cover (padded F l) a
  ∃ g : Finset (Fin p) → ℝ,
    let ψ := fun J => upperIntersection F J t + g J
    g ∅ = 0 ∧
    |gaussianMaxCDF F t + partialSum g univ m - v| ≤ q ∧
    (∀ J ⊆ I, |ψ J| ≤ W J) ∧
    (∀ J, J.card ≤ m → |ψ J| ≤ (1+∑ j ∈ J,d j)*W J) ∧
    ∀ J ⊆ I, J.Nonempty → J.card ≤ m → admissible u d J →
      ∀ h : Fin p → ℝ, h = -z ∨ h = z →
      |(Base.sample ν n).real (tangentSet y P t h J)-ψ J| ≤ (∑ j ∈ J,d j)*W J

theorem zero_joint (F : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :
    upperIntersection F ∅ t = 1 := by
  let μ := WildCountSupport.PopulationAssembly.standardArray p
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have e : exceed (WildCountSupport.PopulationAssembly.correlatedObservation F) ∅ t = Set.univ :=
    by ext; simp [exceed]
  unfold upperIntersection
  rw [e]
  exact measureReal_univ_eq_one

theorem sum_both [NeZero p] (law : dataClass Q M κ K)
    (fac : ∀ i j, (∑ r,F i r*F j r)=correl Q i j)
    (kp : 0 < K) (ep : 0 < η) (eu : η < 1) (cn : 0 ≤ c)
    (lo : η ≤ gaussianMaxCDF F s) (hi : gaussianMaxCDF F s ≤ 1-η)
    (short : s-l ≤ c/√(logSize 1 p)) (ls : l ≤ s) (lt : l ≤ t)
    (pm : Measurable P) (mp : 1 ≤ m) (lb : 1 ≤ L) (an : 0 ≤ a)
    (bn : (1/2:ℝ)^m ≤ b) (dn : ∀ j, 0 ≤ d j)
    (charge : (∑ j, coeff (schedule L 10) (cover (padded F l) a) j*d j) ≤
      (1+(paddedCost K η c L a+6))*b)
    (budget : summationCost K η c L a*b + q ≤ e)
    (fits : IntersectionEstimate ν F y P z d m l t L a v q) :
    paired ν y (ordinarySet (schedule L 10) d) z P t v e := by
  obtain ⟨g,zero,atg,major,all,test⟩ := fits
  let ψ := fun J => upperIntersection F J t + g J
  let u := schedule L 10
  let w := padded F l
  have un (i) : 0 ≤ u i := by
    have ln := zero_le_one.trans lb
    unfold u schedule; positivity
  have one : 1 ≤ u 1 := by
    unfold u schedule
    exact one_le_mul_of_one_le_of_one_le lb (one_le_pow₀ (by simp))
  have layer1 := padded_budget (show 0 ≤ 2*a by positivity) (lower_count law fac kp ep eu cn lo hi short ls (by positivity))
  have layer2 : generating (gaussianAtoms F t) 2 ≤ genBudget K η c 2 := by
    by_cases ts : t ≤ s
    · exact lower_count law fac kp ep eu cn lo hi (by linarith only [short,lt]) ts (by norm_num)
    letI : IsProbabilityMeasure (WildCountSupport.PopulationAssembly.standardArray p) :=
      Measure.pi.instIsProbabilityMeasure _
    have mon (J : Finset (Fin p)) : cover (gaussianAtoms F t) 2 J ≤ cover (gaussianAtoms F l) 2 J := by
      unfold cover
      rw [atoms_are_intersections,atoms_are_intersections]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact measureReal_mono (fun _ h j hj => lt_of_le_of_lt lt (h j hj))
    refine le_trans ?_ (lower_count law fac kp ep eu cn lo hi short ls (by norm_num : (0:ℝ)≤2))
    rw [←cover_sum,←cover_sum]
    exact sum_le_sum (fun j _ => mon j)
  have p1 := mul_le_mul bn layer1 (show 0 ≤ generating w (2*a) by
    rw [←cover_sum];exact sum_nonneg (fun _ _ => cover_nn (padded_nn _ _) (by positivity) _))
      ((by positivity : (0:ℝ) ≤ (1/2:ℝ)^m).trans bn)
  have p2 := mul_le_mul bn layer2 (show 0 ≤ generating (gaussianAtoms F t) 2 by
    rw [←cover_sum];exact sum_nonneg (fun _ _ => cover_nn (atoms_pos _ _) (by positivity) _))
      ((by positivity : (0:ℝ) ≤ (1/2:ℝ)^m).trans bn)
  have a₀ : |partialSum ψ univ m - v| ≤ (1/2:ℝ)^m*generating (gaussianAtoms F t) 2 + q :=
    signed_center mp atg
  have cost : (1/2:ℝ)^m*generating w (2*a)+10*(∑ j,coeff u (cover w a) j*d j)+
      |partialSum ψ univ m-v| ≤ e := by
    unfold summationCost at budget
    unfold w u
    linarith only [budget,p1,p2,charge,a₀]
  have side (h : Fin p → ℝ) (sh : h = -z ∨ h = z) :
      Nonempty (Cells (Base.sample ν n) (pattern y P t (ordinarySet u d) h) v e) := by
    refine tangent_cells pm mp (padded_nn _ _) an (schedule_mono (zero_le_one.trans lb) 10)
      un one dn major all ?_ cost
    intro J sub le pass
    rcases eq_empty_or_nonempty J with rfl|ne
    · have emp : tangentSet y P t h ∅ = Set.univ := by ext; simp [tangentSet]
      simp only [emp,measureReal_univ_eq_one,zero_joint,zero,add_zero,sub_self,
        abs_zero,sum_empty,zero_mul,le_refl]
    exact test J sub ne le pass h sh
  exact ⟨side _ (Or.inl rfl),side _ (Or.inr rfl)⟩
#print axioms sum_both
end OrdinaryWildThreeHalves.Calibration.Endpoints
