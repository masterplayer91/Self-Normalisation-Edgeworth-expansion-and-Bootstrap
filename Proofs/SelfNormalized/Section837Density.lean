import SelfNormalized.Section837Uniform
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open WildOrthantGeometry (bil)
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {u : Fin k ↪ Fin p}
variable {ι : Type*} [Fintype ι] (w : Weights ι p)
variable {ν : ProbabilityMeasure ℝ} {l : ℝ} {ω : Fin p → ℝ}
open OrdinaryWildThreeHalves.AdaptiveSieve
open EvenFit (fitDual fitStd raw pop)
variable {s : ℝ}

/-- The polynomial appearing inside the Gaussian expectation, in terms
of its two normalized response tensors. The uncentered quadratic mark
and the centered cubic mark come from the original sample. -/
def polynomial (P : ProbabilityMeasure (Fin p → ℝ))
    (F : Matrix (Fin p) (Fin p) ℝ) (ν : ProbabilityMeasure ℝ)
    (x y : Rows n p) (J : Finset (Fin p)) (l α t : ℝ) :=
  let u := ordered J
  signedModel (fitDual P u (fun j => F (u j))) (EvenFit.raw u y-pop u P) t u y
    (moveCoeff w ν l α x y u)

def densityNorm (P : ProbabilityMeasure (Fin p → ℝ))
    (F : Matrix (Fin p) (Fin p) ℝ) (ν : ProbabilityMeasure ℝ)
    (x y : Rows n p) (J : Finset (Fin p)) (l α t : ℝ) :=
  √(∫ z,polynomial w P F ν x y J l α t z ^ 2 ∂fitStd p)

theorem density_norm [NeZero n] [NeZero p] (law : dataClass P M κ K)
    (fac : ∀ i j, (∑ r,F i r*F j r)=correl P i j)
    (kp : 0 < κ) (wt : boundedWeights ν B) (bn : 0 ≤ B)
    (fit : admissibleFit x y D B) (de : D = logSize n p)
    (ht : |t| ≤ a*√D) (hl : 1 ≤ H)
    (ow : ∀ j,tensorWeight w j ≤ ω j)
    (sn : 0 ≤ s) (paid : bill (D^3/n) s (D^3/(n:ℝ)^2) ω x ≤ b)
    (rb : D^3/n ≤ b) (tiny : 16*b ≤ 1)
    (lo : 0 ≤ l) (ld : l ≤ D) (aa : α^2*l ≤ A)
    (ok : admissible (schedule H 10) (feeCol (D^3/(n:ℝ)^2) b x) J) :
    MemLp (polynomial w P F ν x y J l α t) 2 (fitStd p) ∧
    densityNorm w P F ν x y J l α t ≤ exp ((34*exponent κ B A a)*D) := by
  subst D
  let E := exponent κ B A a
  let R := exp (E*logSize n p)
  have an := (mul_nonneg (sq_nonneg α) lo).trans aa
  obtain ⟨sc,rk,fr,mr,bb,tm⟩ := poly_ready J kp an bn ht
  have dd := logSize_ge_one n p
  have dp := zero_lt_one.trans_le dd
  have bp := (by positivity : (0:ℝ) ≤ logSize n p ^3/n).trans rb
  have g := ordered_factor law kp fac (ordered J) sc.kk rk
  have yb (i j) : Mag R 1 (y i (ordered J j)) :=
    entry_bound sc dd fit fr _ (admitted_entry dd rb hl ok j) i
  have vm := centered_bound (u:=ordered J) sc yb
  have dm := delta_bound (u:=ordered J) sc yb fac (factor_unit law fac)
  have u := marks w (B:=B) dd sn ow paid tiny lo ld aa
  have v := coeff_mark w sc dd bn mr u tiny bp
  have c := coeff_bound w sc wt bb vm v
  have hs := signed_sq sc g dm tm vm c
  refine ⟨hs.mem, ?_⟩
  refine le_trans (b:=R^34) (Real.sqrt_le_iff.mpr ⟨hs.pos,hs.bound⟩) ?_
  unfold R E
  rw [←exp_nat_mul]
  apply exp_le_exp.mpr
  push_cast;exact le_of_eq (by ring)
#print axioms density_norm
end OrdinaryWildThreeHalves.Calibration.Endpoints
