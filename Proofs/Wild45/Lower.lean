import Wild45.Rules
import Wild45.Transfer
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}


def err (Q : RowLaw 1) (R : Rule) (η a : ℝ) (n : ℕ) :=
  |(sample Q n).real (event R η a n) - a|

def worst (q : ℝ) (R : Rule) (η : ℝ) (n : ℕ) :=
  sSup ((fun Q => sSup ((fun a => err Q R η a n) '' Set.Icc η (1-η))) '' Family q)

theorem le_worst {Q : RowLaw 1} (hQ : Q ∈ Family q) (R : Rule)
    (ep : 0 < η) (ha : a ∈ Set.Icc η (1-η)) (n : ℕ) :
    err Q R η a n ≤ worst q R η n := by
  have bd (L : RowLaw 1) (y : ℝ) (hy : y ∈ Set.Icc η (1-η)) :
      err L R η y n ≤ 1 := by
    unfold err
    have u : (sample L n).real (event R η y n) ≤ 1 := measureReal_le_one
    have l : 0 ≤ (sample L n).real (event R η y n) := measureReal_nonneg
    exact abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hb (L : RowLaw 1) : 1 ∈ upperBounds
      ((fun y => err L R η y n) '' Set.Icc η (1-η)) := by
    rintro _ ⟨y,hy,rfl⟩
    exact bd _ y hy
  unfold worst
  apply (le_csSup ⟨1,hb Q⟩ ⟨a,ha,rfl⟩).trans
  refine le_csSup ?_ ⟨Q,hQ,rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨L,_,rfl⟩
  exact csSup_le ⟨_,a,ha,rfl⟩ (hb L)

def oneCoverage (R : Rule) (η a x : ℝ) (n : ℕ) :=
  one (amplitude x n) (event R η a n)

/-- Only a probability conditional on one mark is used. The nominal level
can even vary with sample size. -/
def Separated (R : Rule) (η : ℝ) : Prop :=
  ∃ x d : ℝ, 0 < x ∧ 0 < d ∧ ∀ᶠ n : ℕ in atTop,
    ∃ a ∈ Set.Icc η (1-η), d ≤ |oneCoverage R η a x n - a|

def Lower (q : ℝ) (R : Rule) (η : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * rate q n ≤ worst q R η n

/-- Transfer to the exact two suprema. This does not use an approximation
to Gaussian-sample coverage, or any growing-dimension hypothesis. -/
theorem lower_of_separated (hq : 2 < q) (ep : 0 < η) (eu : η < 1/2)
    {R : Rule} (s : Separated R η) : Lower q R η := by
  obtain ⟨x,d,xp,dp,sep⟩ := s
  refine ⟨d*x^(-q)/4, by positivity, ?_⟩
  filter_upwards [schedule xp hq dp, sep] with n hn hs
  obtain ⟨np,a1,r0,rh,rm,rid,rs⟩ := hn
  obtain ⟨a,ha,dh⟩ := hs
  have r1 : freq x q n ≤ 1 := by linarith
  have s1 : (n:ℝ)*freq x q n ≤ 1 := (rs.trans (min_le_left ..)).trans (by norm_num)
  have h := two_errors (by positivity) s1 (rs.trans (min_le_right ..)) dh
    (split r0 r1 (amplitude x n) a np (event_meas R ep eu ha n))
  have i : P (amplitude x n) (freq x q n) r1 ∈ Family q :=
    ⟨_,_,r1,a1,r0,rh,rm.le,rfl⟩
  have j : P (amplitude x n) 0 (by norm_num) ∈ Family q :=
    ⟨_,_,by norm_num,a1,le_rfl,by norm_num,by simp,rfl⟩
  rw [rid] at h
  exact (le_of_eq (by ring)).trans (h.trans (max_le (le_worst i R ep ha n) (le_worst j R ep ha n)))

theorem separated_of_limit {R : Rule} (ha : a ∈ Set.Icc η (1-η)) (xp : 0 < x)
    (lim : Tendsto (oneCoverage R η a x) atTop (𝓝 b)) (ne : b ≠ a) :
    Separated R η := by
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  refine ⟨x,|b-a|/2,xp,half_pos pos,?_⟩
  filter_upwards [((lim.sub_const a).abs).eventually (le_mem_nhds (half_lt_self pos))]
    with n hn
  exact ⟨a,ha,hn⟩

end Wild45
#print axioms Wild45.lower_of_separated
#print axioms Wild45.separated_of_limit
