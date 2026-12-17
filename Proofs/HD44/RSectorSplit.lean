import HD44.RSectorMap
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}

variable {b c u s : ℝ} {J : Finset (Fin p)} {L : Fin k → Fin p → Params p}
namespace Sector
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


theorem norm_pos (sy : safe D) (j : Fin p) : 0 < columnNorm D j :=
  lt_of_le_of_ne (Real.sqrt_nonneg _) (sy j).symm

theorem zero_level (sy : safe D) (u : ℝ) :
    level D 0 0 u = threshold D u := by
  funext j
  simp [level,aug_norm,threshold,sqrt_sq (norm_pos sy j).le]

theorem dir_zero (G : Controlled D I b) (sy : safe D) (J : Finset (Fin p)) (diag : Bool) :
    direction G u J diag (0,u) = 0 := by
  funext i
  have eq : offset D u J diag i (0,u) = 0 := by
    funext j
    cases diag <;> fin_cases i <;> simp [offset,zero_level sy,raw,along1,along2]
  rw [direction,eq,map_zero]; rfl

theorem dir_eq (G : Controlled D I b) (J : Finset (Fin p)) (z : Params p × ℝ) :
    direction G u J false z = G.lift.dirs J (threshold D u)
        (level D z.1.1 z.1.2 z.2) (z.1.1+z.1.2) 0 0 ∧
    direction G u J true z = G.lift.dirs J (threshold D u)
        (level D z.1.1 z.1.2 z.2) 0 z.1.1 z.1.2 := by
  constructor <;> funext i <;> fin_cases i <;>
    simp only [direction,Controlled.lift,Lift.dirs,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two] <;>
    apply congrArg G.map <;> funext j <;> simp [offset,raw,along1,along2]

theorem local_split (G : Controlled D I b) (sy : safe D) (up : 0 < u) (diag : Bool) :
    (if diag then directDiag D I else direct D I) =ᶠ[𝓝 ((0:Params p),u)]
      fun z => ∑ J ∈ I.powerset, mass (baseSet D I J (threshold D u)) (direction G u J diag z) := by
  have h : ∀ᶠ z : Params p × ℝ in 𝓝 (0,u), 0 < z.2 :=
    continuous_snd.continuousAt.eventually (lt_mem_nhds up)
  filter_upwards [h] with z hz
  have lp : ∀ j ∈ I, 0 ≤ level D z.1.1 z.1.2 z.2 j :=
    fun j _ => (mul_pos hz (aug_pos sy _ _ j)).le
  cases diag
  · simp only [Bool.false_eq_true,if_false,direct]
    rw [pieces D _ _ _ lp]
    apply sum_congr rfl
    intro J _
    rw [(dir_eq (u:=u) G J z).1,G.lift.section_mass]
  · simp only [if_true,directDiag,aug_hit sy]
    rw [pieces D _ _ _ lp]
    apply sum_congr rfl
    intro J _
    rw [(dir_eq (u:=u) G J z).2,G.lift.section_mass]

theorem base_mass (D : Rows m p) (I J : Finset (Fin p)) (l : Vec p) :
    (law m).real (sector D I l 0 0 0 J) = (Winner.freq m).real (baseSet D I J l) := by
  have e : sector D I l 0 0 0 J =
      Set.univ ×ˢ (Set.univ ×ˢ baseSet D I J l) := by
    ext z
    simp [sector,baseSet,affine]
  rw [e]
  simp [measureReal_def,law,Measure.prod_prod]

theorem sum_mass [NeZero p] [NeZero m] (sy : safe D) (up : 0 < u)
    (I : Finset (Fin p)) :
    ∑ J ∈ I.powerset,(Winner.freq m).real (baseSet D I J (threshold D u)) = hits D u I := by
  have h : ∀ j ∈ I, 0 ≤ threshold D u j := fun j _ => (mul_pos up (norm_pos sy j)).le
  have e : gram (aug D 0 0) = gram D := by funext i j; simp [aug,extended_gram]
  simp_rw [←base_mass]
  rw [←pieces D 0 0 0 h,←zero_level sy,←aug_hit sy,hits_gram e]

end Sector
end HD44.Six.Counts.SparseRank.Tilt.Jet
