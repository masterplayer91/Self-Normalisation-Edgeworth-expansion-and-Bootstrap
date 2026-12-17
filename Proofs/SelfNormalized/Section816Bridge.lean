import Theorem43SingleCurvature
import SelfNormalized.Section814Thm42H
import SelfNormalized.Section814CorrData

/-! A common row law for the two experiments. -/
open Real MeasureTheory ProbabilityTheory Set Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge
open DoubleWild
open SelfNormalized.Specification (projectedGap)
open SelfNormalized.WildCube (Data relaxed)
variable {n p : ℕ} {P:ProbabilityMeasure (Vec p)} {M κ K b ρ S:ℝ}
set_option maxHeartbeats 1600000

theorem as_data [NeZero n] (hd:dataClass P M κ K)
    (hc:ProjCramer P S b ρ n) (bp:0<b) : Data S M κ K b ρ n P := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    exact ⟨(hd.1 j).1,by simpa only [SelfNormalized.Specification.correl,sq] using (hd.1 j).2.1⟩
  · intro j
    simpa only [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,Even.pow_abs (by decide : Even 4)]
      using And.intro (hd.1 j).2.2.1 (hd.1 j).2.2.2
  · intro v
    have q:=population_block_spectrum P hd (Function.Embedding.refl (Fin p)) v
    simp only [WildOrthantGeometry.bil,energy,blockPopulation,Function.Embedding.refl_apply,←mul_assoc] at q
    exact q
  · have e:log (exp 1 * n)=1+log n:=by
      rw [log_mul (exp_pos _).ne' (Nat.cast_ne_zero.mpr (NeZero.ne n)),log_exp]
    intro J ne card s t bound
    exact hc J ne (by rwa [e]) s t (Real.le_sqrt_of_sq_le bound)

def upper (p:ℕ) (s:ℝ) : Set (Vec p) := {x|∀j,x j≤s}
theorem rectangle (p:ℕ) (s:ℝ) : SelfNormalized.Specification.isRectangle (upper p s) :=
  ⟨fun _=>Iic s, fun _=>ordConnected_Iic,rfl⟩

theorem g_eq (A:Matrix (Fin p) (Fin p) ℝ) (s:ℝ) :
    SelfNormalized.Specification.gaussianBoundary A (upper p s) 0 = gaussianMaxCDF A s := by
  unfold SelfNormalized.Specification.gaussianBoundary
  simp only [Pi.zero_apply,add_zero,sqrt_one,div_one]
  rfl

def correction (P:ProbabilityMeasure (Vec p)) (n:ℕ)
    (A:Matrix (Fin p) (Fin p) ℝ) (s:ℝ) :=
  (√n)⁻¹*SelfNormalized.Specification.signedCoefficient P A (upper p s) 2 1

open SelfNormalized SelfNormalized.Specification SelfNormalized.Experiments in
theorem deterministic_upper {M κ K b ρ : ℝ}
    (m0 : 0 ≤ M) (kp : 0 < κ) (Kp : 0 < K) (bp : 0 < b) (r0 : 0 ≤ ρ) (r1 : ρ < 1) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ), Data S M κ K b ρ n P →
      (∀ i j, (∑ l, A i l * A j l) = correl P i j) →
      ∀ t : ℝ, |rectangleMass P n (upper p t) - gaussianMaxCDF A t - correction P n A t| ≤
        C * relaxed n p := by
  have high := (Manuscript.theorem_2_5 2 (by decide) (δ:=1) (by norm_num)
    (by norm_num) m0 kp Kp bp r0 r1).1
  obtain ⟨C,S,cp,sp,H⟩ := AuditRevision.two_term_of_high_order high
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ P A h fac t
  have hn := NeZero.pos n
  have hp := NeZero.pos p
  have mom : momentBound P (3+1) M := by norm_num; exact h.fourth
  have bound := H n p hn hp P A h.std mom h.spectrum fac h.gap (upper p t) (rectangle p t)
  rw [expansion_two_terms, g_eq, ← sub_sub, show (3+1:ℝ)=4 by norm_num,
      show (4+1:ℝ)=(5:ℕ) by norm_num, Real.rpow_natCast] at bound
  have logbound := RowCoefficient.fourthLogCut hn hp
  have pos : 0 ≤ PopulationAssembly.logCut (tailScale n p 4 + (ell p)^3 / n) := by
    unfold PopulationAssembly.logCut
    exact add_nonneg zero_le_one (le_max_left ..)
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ cp.le
  calc
    _ ≤ (ell p)^3 / (n:ℝ) + tailScale n p 4 * (1 + log n)^5 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos logbound 5)
        (show 0 ≤ tailScale n p 4 by rw [RowCoefficient.fourthTail hp]; positivity))
    _ = relaxed n p := by rw [RowCoefficient.fourthTail hp]; unfold relaxed; ring

end OrdinaryWildThreeHalves.Section811.Bridge
