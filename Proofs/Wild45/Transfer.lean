import Wild45.Mixture
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}


/-- Acceptance given exactly one uniformly placed exceptional observation.
No assumption of permutation symmetry is needed. -/
def one (A : ℝ) (E : Set (Rows n 1)) :=
  (∑ i : Fin n, massAt A E {i}) / (n : ℝ)

theorem split (r0 : 0 ≤ r) (r1 : r ≤ 1) (A a : ℝ) (np : 0 < n)
    {E : Set (Rows n 1)} (me : MeasurableSet E) :
    |((sample (P A r r1) n).real E - a) -
      (1-n*r)*((sample (P A 0 (by norm_num)) n).real E - a) -
      n*r*(one A E-a)| ≤ (n*r)^2 := by
  have h := expansion r0 r1 A me
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hn : (n : ℝ) ≠ 0 := by positivity
  rw [pure A me]
  refine le_trans (le_of_eq (congrArg abs ?_)) (h.trans ?_)
  · unfold one
    field_simp
    ring
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg (α:=ℝ) n)]) (sq_nonneg _)

theorem two_errors {v w u t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (td : t ≤ d / 2) (du : d ≤ |u|) (h : |v - (1-t)*w - t*u| ≤ t^2) :
    d*t/4 ≤ max |v| |w| := by
  have ht : t*d ≤ |t*u| := by
    rw [abs_mul, abs_of_nonneg t0]
    exact mul_le_mul_of_nonneg_left du t0
  have hh : |t*u| ≤ |v| + |w| + t^2 := by
    calc
      _ = |(v-(1-t)*w) - (v-(1-t)*w-t*u)| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans <| add_le_add ((abs_sub _ _).trans <|
        add_le_add le_rfl (by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr t1)]
          exact mul_le_of_le_one_left (abs_nonneg _) (by linarith))) h
  nlinarith [le_max_left |v| |w|, le_max_right |v| |w|, mul_le_mul_of_nonneg_left td t0]

def amplitude (x : ℝ) (n : ℕ) := x * Real.sqrt n
def freq (x q : ℝ) (n : ℕ) := x^(-q) * (n:ℝ)^(-q/2)
def rate (q : ℝ) (n : ℕ) := (n:ℝ)^((1:ℝ)-q/2)

theorem schedule (xp : 0 < x) (hq : 2 < q) (dp : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ 1 ≤ amplitude x n ∧ 0 ≤ freq x q n ∧
      freq x q n ≤ 1/2 ∧ freq x q n * (amplitude x n)^q = 1 ∧
      n * freq x q n = x^(-q) * rate q n ∧
      (n:ℝ) * freq x q n ≤ min (1/2) (d/2) := by
  have ht : Tendsto (fun n : ℕ => amplitude x n) atTop atTop :=
    by
      simp only [amplitude, sqrt_eq_rpow]
      exact ((tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop xp
  have hz : Tendsto (fun n : ℕ => x^(-q) * rate q n) atTop (𝓝 0) := by
    have v := (tendsto_rpow_neg_atTop (show 0 < q/2-1 by linarith)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa [Function.comp_def,rate,neg_sub] using v.const_mul (x^(-q))
  filter_upwards [eventually_gt_atTop (0:ℕ), ht.eventually (eventually_ge_atTop 1),
    hz.eventually (ge_mem_nhds (show (0:ℝ) < min (1/2) (d/2) by positivity))] with n np a1 h
  have pn : 0 < (n:ℝ) := by positivity
  have nl : 1 ≤ (n:ℝ) := by exact_mod_cast np
  have idn : (n:ℝ) * freq x q n = x^(-q) * rate q n := by
    unfold freq rate
    rw [show 1-q/2 = 1+(-q/2) by ring, rpow_add pn, rpow_one]
    ring
  have fr : 0 ≤ freq x q n := by unfold freq; positivity
  rw [←idn] at h
  refine ⟨np,a1,fr, (le_mul_of_one_le_left fr nl).trans (h.trans (min_le_left ..)),?_,idn,h⟩
  unfold freq amplitude
  rw [mul_rpow xp.le (sqrt_nonneg _),sqrt_eq_rpow,←rpow_mul pn.le]
  calc
    _ = (x^(-q)*x^q)*((n:ℝ)^(-q/2)*(n:ℝ)^((1/2:ℝ)*q)) := by ring
    _ = 1 := by
      rw [←rpow_add xp,←rpow_add pn,neg_add_cancel,show -q/2+1/2*q=0 by ring]
      simp

end Wild45
#print axioms Wild45.split
#print axioms Wild45.two_errors
#print axioms Wild45.schedule
