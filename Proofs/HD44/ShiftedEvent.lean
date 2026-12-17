import HD44.ShiftPrice
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

def shiftBase (T κ H s : ℝ) := growth T κ (s+jitter (massCost T κ+7) H)

theorem shiftBase_one (tn : 0 ≤ T) (kp : 0 < κ) (H s : ℝ) : 1 ≤ shiftBase T κ H s := by
  unfold shiftBase growth
  exact one_le_exp_iff.mpr (add_nonneg (massCost_nn tn kp.le) (by positivity))

def Above (E : Set (Vec p)) (G : Mat p) (I : Finset (Fin p)) (σ : I → Bool)
    (level : ℝ) := ∀ x ∈ E, ∀ j ∈ I, level < signVec I σ j * G.mulVec x j

theorem moved_event (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (ne : I.Nonempty) (σ : I → Bool)
    (sg : ∀ j,(I.card:ℝ)*(Dsize n p)^2*dot (G j-F j) (G j-F j) ≤ H)
    (ev : Above E G I σ (q-s/√(Dsize n p))) :
    (freq p).real E ≤ (shiftBase T κ H s ^ I.card + 9) * joint (table F q) I := by
  let z := jitter (massCost T κ+7) H
  let D := Dsize n p
  let S₀ := ⋃ j,{x | z / √D < |dot (G j-F j) x|}
  obtain ⟨h,hv,hu⟩ := orthant_move kp law fac loc _ (signVec_abs I σ) (s+z)
  let S₁ := {x : Vec p | h+x ∈ orthant F q I (signVec I σ)}
  have inc : E ⊆ S₀ ∪ S₁ := by
    intro x hx
    apply or_iff_not_imp_left.mpr
    intro nv j hj
    have r : |dot (G j-F j) x| ≤ z / √D := le_of_not_gt fun h =>
      nv (Set.mem_iUnion.mpr ⟨j,h⟩)
    have w : signVec I σ j * (G.mulVec x j - F.mulVec x j) ≤ z / √D := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,signVec_abs I σ j hj,one_mul]
      rw [dot_sub] at r;exact r
    rw [mulVec_add,Pi.add_apply,mul_add,hv j hj,add_div]
    unfold D at w
    linarith only [w,ev x hx j hj]
  have jn := joint_nn (table_nn F q) I
  have r := (all_noise kp law fac loc ne sg).trans
    (mul_le_of_le_one_left jn loc.small)
  have un : 0 ≤ growth T κ (s+z)^I.card + 8 := by unfold growth;positivity
  have u := hu.trans (mul_le_mul_of_nonneg_left (orthant_le F q I σ) un)
  refine (measureReal_mono inc).trans ((measureReal_union_le _ _).trans
    ((add_le_add r u).trans_eq ?_))
  unfold shiftBase;unfold z;ring

def CloseBlock (P : RowLaw p) (Q : Mat p) (I : Finset (Fin p)) (D R : ℝ) :=
  ∀ i j, (j ∉ I → Q i j = correl P i j) ∧
    (I.card:ℝ)*D* |Q i j-correl P i j| ≤ R

theorem block_energy (cl : CloseBlock P Q I r R) (rp : 0 ≤ r) (i : Fin p) :
    (I.card:ℝ)*r^2*dot ((Q-corrMat P) i) ((Q-corrMat P) i) ≤ R^2 := by
  rcases eq_empty_or_nonempty I with rfl|ne
  · simp;positivity
  have ci : 0 < (I.card:ℝ) := by exact_mod_cast ne.card_pos
  let v := (Q-corrMat P) i
  have e : dot v v = ∑ j ∈ I,v j*v j := by
    symm;apply sum_subset (subset_univ _)
    intro j _ hj
    have a : v j = 0 := sub_eq_zero.mpr ((cl i j).1 hj)
    rw [a,zero_mul]
  change (I.card:ℝ)*r^2*dot v v ≤ R^2
  apply le_of_mul_le_mul_left _ ci
  rw [e,←mul_assoc,mul_sum]
  have up : ∀ j ∈ I, (I.card:ℝ)*(I.card*r^2)*(v j*v j) ≤ R^2 := by
    intro j _
    have vj : I.card*r* |v j| ≤ R := (cl i j).2
    have sq := pow_le_pow_left₀ (show 0 ≤ I.card*r* |v j| from
      mul_nonneg (mul_nonneg ci.le rp) (abs_nonneg _)) vj 2
    rw [mul_pow,sq_abs] at sq
    exact le_trans (le_of_eq (by ring)) sq
  simpa using (sum_le_sum up)

theorem close_factor (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (ps : Q.PosSemidef) (cl : CloseBlock P Q I (Dsize n p) R) :
    ∃ G : Mat p, G*G.transpose = Q ∧ ∀ j,
        (I.card:ℝ)*(Dsize n p)^2*dot (G j-F j) (G j-F j) ≤ R^2/κ := by
  obtain ⟨G,gq,gd⟩ := coupled law.spec kp fac ps
  refine ⟨G,gq,?_⟩
  intro j
  rw [le_div_iff₀ kp]
  have dp := zero_le_one.trans (size_lb (n:=n) (p:=p))
  have h := mul_le_mul_of_nonneg_left (gd j)
    (show 0 ≤ (I.card:ℝ)*Dsize n p^2 by positivity)
  linarith only [h,block_energy cl dp j]

end Counts
end HD44.Six
