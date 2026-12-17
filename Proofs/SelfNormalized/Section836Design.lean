import SelfNormalized.Section836Trials
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open WildCountSupport.Specification (correl)
open Base
variable {ι : Type*} [Fintype ι] (w : Weights ι p)
variable {ν : ProbabilityMeasure ℝ} {x : Rows n p} {Q : ProbabilityMeasure (Fin p → ℝ)}
variable {F : Matrix (Fin p) (Fin p) ℝ}
variable {b f h a q c l u e T U R r₀ C₀ : ℝ}
variable {N : (Fin n → ℝ) → ℝ}
def singletonLimit (L : ℝ) := 1/(2*schedule L 10 1)

theorem singleton_bounds (lb : 1 ≤ L) :
    0 < singletonLimit L ∧ singletonLimit L ≤ 1 ∧ 16*singletonLimit L ≤ 1 := by
  have hi : 16 ≤ 2*schedule L 10 1 := by unfold schedule;push_cast;linarith
  have hp : 0 < 2*schedule L 10 1 := by linarith only [hi]
  unfold singletonLimit
  refine ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith only [hi]),?_⟩
  rw [←mul_div_assoc]
  exact (div_le_iff₀ hp).mpr (by linarith only [hi])

/-- A samplewise construction. The original and first-draw exceptions
are chosen before selecting s, the tensor, and the retained columns. -/
theorem uniform_design (ι : Type*) [Fintype ι] (mn : 0 ≤ M) (kp : 0 < K) (ep : 0 < η) (eu : η < 1)
    (cn : 0 ≤ c) (lb : 1 ≤ L) (bt : 1 ≤ B) :
    ∃ H V Z : ℝ, 0 < H ∧ 0 ≤ V ∧ 0 < Z ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p]
      (Q : ProbabilityMeasure (Fin p → ℝ)) (ν : ProbabilityMeasure ℝ),
      dataClass Q M κ K → boundedWeights ν B →
    let D := logSize n p
    let R := D^3/n
    let r := D^3/(n:ℝ)^2
    ∃ G : Set (Rows n p), (sample Q n).real G ≤ Z*R ∧
    ∀ x ∉ G, x ∉ originalBad M D ∧
    ∃ E : Set (Fin n → ℝ), (sample ν n).real E ≤ 22*R ∧
    ∀ (F : Matrix (Fin p) (Fin p) ℝ) (s l : ℝ),
      (∀ i j,(∑ t,F i t*F j t)=correl Q i j) →
      η ≤ gaussianMaxCDF F s → gaussianMaxCDF F s ≤ 1-η →
      s-l ≤ c/√(logSize 1 p) → l ≤ s →
    ∀ (w : Weights ι p) (U : ℝ), 0 ≤ U →
    let ω := jointWeights F l L U w
    let b := bill R H r ω x
    let d := feeCol r b x
    let I := ordinarySet (schedule L 10) d
    R ≤ b ∧ (∑ j,ω j) ≤ paddedCost K η c L U+6 ∧
    (∀ j,tensorWeight w j ≤ ω j) ∧
    (b ≤ singletonLimit L →
    ∀ y, (y=x ∨ ∃ v ∉ E, y=draw x v) →
      Controlled ν x y I l (V*b) D B (jointCoef M B) ∧
      (∀ j t, D^2*(crossTotal (centered y) j t/n-correl Q j t)^2 ≤
        productsCoef B M*(colRisk D x j+colRisk D x t))) := by
  obtain ⟨tp,tu,_⟩ := singleton_bounds lb
  obtain ⟨H,V,Z,hp,vn,zp,rule⟩ := uniform_arrays (κ:=κ) mn kp ep eu cn tp tu bt
  refine ⟨H,V,Z+(9+M),hp,vn,by positivity,?_⟩
  intro n p _ _ Q ν law wt D R r
  have dd : 1 ≤ D := logSize_ge_one n p
  have dp := zero_lt_one.trans_le dd
  have rp : 0 ≤ R := by unfold R;positivity
  have ln := zero_le_one.trans lb
  obtain ⟨G,bad,hg⟩ := rule n p Q ν law wt
  refine ⟨G ∪ originalBad M D,(measureReal_union_le ..).trans ?_,?_⟩
  · rw [add_mul]
    refine add_le_add bad ((original_prob law mn).trans ?_)
    unfold R
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ dd)) (by positivity)
  intro x hx
  obtain ⟨E,be,fe⟩ := hg x (fun z => hx (Or.inl z))
  refine ⟨fun z => hx (Or.inr z),E,be,?_⟩
  intro F s l fac lo hi short ls w U un ω b d I
  obtain ⟨low,ow,dom,mass⟩ := joint_weights w law fac kp ep eu cn lo hi short ls ln un
  have rb : R ≤ b := (fees (by unfold r;positivity : 0 ≤ r) hp.le rp
    (cover_nn (padded_nn F l) un)
    (fun k => show 0 ≤ schedule L 10 k by unfold schedule;positivity)
    mass dom (le_refl b)).1
  refine ⟨rb,mass,ow,?_⟩
  intro small y hy
  obtain ⟨cov,_,tests⟩ := fe y hy
  have sp : 0 < schedule L 10 1 := by have := zero_lt_one.trans_le lb;unfold schedule;positivity
  exact ⟨tests F s l fac lo hi short ls ω I low
    (fun _ j => deletion_threshold sp small j),cov⟩
#print axioms uniform_design
end OrdinaryWildThreeHalves.Calibration.Endpoints
