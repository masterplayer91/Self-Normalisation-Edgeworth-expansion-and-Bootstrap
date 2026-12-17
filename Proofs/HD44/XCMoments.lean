import HD44.XCPath
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
open Tilt
open TrialPoly (Coord Arr)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {x : Slot p → ℝ} {D : Rows m p}

open Window Osc Osc.Cubic
open Tilt.Jet (mon4 mon6 Tuple coef4 coef33)

theorem third_moment (P : RowLaw p) (n : ℕ) [NeZero n] (i j k : Fin p) :
    Integrable (fun x => clip n x i * clip n x j * clip n x k) (P:Measure (Vec p)) ∧
    Osc.Cubic.Observed.delta P n (.third i j k) = n * (mu n p ^ 3 *
      ∫ x, clip n x i * clip n x j * clip n x k ∂(P:Measure (Vec p))) := by
  obtain ⟨e,h,f⟩ := three_label i j k
  have mp := mu_pos (n:=n) (p:=p)
  constructor
  · have b := (atom_int P n (e:=e) (by omega) (by omega)).const_mul ((mu n p^3)⁻¹)
    simpa only [atom,h,f,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero 3 mp.ne'),one_mul] using b
  rw [delta_eq (s:=.third i j k) (e:=e) (by omega) (by omega) (c:=0) ?_,zero_add]
  · simp only [atom,h,f,integral_const_mul,mul_assoc]
  intro y
  rw [zero_add,Slot.increment,v3]
  apply sum_congr rfl
  intro r _
  simp only [atom,h,f,Correction.z,clip,trim]
  ring

theorem fourth_moment (P : RowLaw p) (n : ℕ) [NeZero n] (t : Tuple p 4) :
    Integrable (fun x => mon4 (clip n x) t) (P:Measure (Vec p)) ∧
    coord4 P n (-covDelta P n) t / mu n p^4 = n *
      ∫ x, mon4 (clip n x) t ∂(P:Measure (Vec p)) := by
  obtain ⟨e,h,f⟩ := four_label (t 0) (t 1) (t 2) (t 3)
  have mp := mu_pos (n:=n) (p:=p)
  constructor
  · have b := (atom_int P n (e:=e) (by omega) h.le).const_mul ((mu n p^4)⁻¹)
    simpa only [mon4,atom,h,f,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero 4 mp.ne'),one_mul] using b
  simp [coord4,addCenter,covDelta,isCov]
  rw [delta_eq (s:=.fourth (t 0) (t 1) (t 2) (t 3)) (e:=e) (by omega) h.le (c:=0) ?_,zero_add]
  · simp only [atom,h,f,integral_const_mul,mon4,mul_assoc]
    field_simp
    ring
  intro y
  rw [zero_add,Slot.increment,v4]
  apply sum_congr rfl
  intro i _
  simp only [atom,h,f,Correction.z,clip,trim]
  ring

theorem paired_moment (P : RowLaw p) (n : ℕ) [NeZero n] (t : Tuple p 6) :
    let μ := (P:Measure (Vec p))
    Integrable (fun z => mon6 (clip n z.1) (clip n z.2) t) (μ.prod μ) ∧
    coord33 P n (-covDelta P n) t / mu n p^6 = (n:ℝ)^2 *
      ∫ z, mon6 (clip n z.1) (clip n z.2) t ∂(μ.prod μ) := by
  obtain ⟨ai,ae⟩ := third_moment P n (t 0) (t 1) (t 2)
  obtain ⟨bi,be⟩ := third_moment P n (t 3) (t 4) (t 5)
  have mp := mu_pos (n:=n) (p:=p)
  refine ⟨ai.mul_prod bi,?_⟩
  simp [coord33,addCenter,covDelta,isCov,ae,be,mon6,integral_prod_mul]
  field_simp
  rw [integral_prod_mul (fun x => clip n x (t 0) * clip n x (t 1) * clip n x (t 2)) (fun x => clip n x (t 3) * clip n x (t 4) * clip n x (t 5))]
  ring

end HD44.Six.Counts.SparseRank.Pop
