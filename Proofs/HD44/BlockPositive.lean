import HD44.MovedJets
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

def elliptic (Q : Mat p) (κ : ℝ) := ∀ x : Vec p, κ*dot x x ≤ dot x (Q.mulVec x)

theorem pop_elliptic (sp : spectralBounds P κ K) : elliptic (corrMat P) κ := by
  intro x
  simpa [dot,corrMat,pow_two,Matrix.mulVec,dotProduct,mul_sum,mul_assoc] using (sp x).1

theorem pair_price {x y v : ℝ} (kp : 0 < κ) (e : k* |v| ≤ κ/2) :
    k*(x*(v*y)) ≥ -(κ/2)*((x*x+y*y)/2) := by
  have c : |(k:ℝ)*v| ≤ κ/2 := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)];exact e
  have z : |x*y| ≤ (x*x+y*y)/2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  have g := mul_le_mul c z (abs_nonneg _) (by linarith)
  rw [←abs_mul] at g
  linarith only [(abs_le.mp g).1]

theorem block_elliptic (kp : 0 < κ) (sp : spectralBounds P κ K)
    (sy : Q.IsHermitian) (dp : 0 < r) (cl : CloseBlock P Q I r R)
    (small : 2*R ≤ κ*r) (ne : I.Nonempty) : elliptic Q (κ/2) := by
  intro x
  let Δ := Q - corrMat P
  have off (i j : Fin p) (h : j ∉ I) : Δ i j = 0 := sub_eq_zero.mpr ((cl i j).1 h)
  have off' (i j : Fin p) (h : i ∉ I) : Δ i j = 0 := by
    have z : Q j i = Q i j := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun sy i) j
    change Q i j - correl P i j = 0
    rw [←z,corr_symm P i j];exact off _ _ h
  have eq : dot x (Δ.mulVec x) = ∑ i ∈ I,∑ j ∈ I, x i * (Δ i j * x j) := by
    unfold dot Matrix.mulVec dotProduct
    simp only [mul_sum]
    symm
    trans ∑ i ∈ I,∑ j,x i*(Δ i j*x j)
    · apply sum_congr rfl
      intro i _
      apply sum_subset (subset_univ _)
      intro j _ h;rw [off _ _ h];ring
    · apply sum_subset (subset_univ _)
      intro i _ h
      apply sum_eq_zero;intro j _;rw [off' _ _ h];ring
  have pair (i j : Fin p) :
      -(κ/2)*((x i*x i + x j*x j)/2) ≤ (I.card:ℝ)*(x i * (Δ i j * x j)) := by
    have u : (I.card:ℝ)* |Δ i j| ≤ κ/2 := by
      apply le_of_mul_le_mul_right _ dp
      change I.card* |Q i j - correl P i j| *r ≤ _
      linarith only [(cl i j).2,small]
    exact pair_price kp u
  have w := sum_le_sum (s:=I) fun i _ => sum_le_sum (s:=I) fun j _ => pair i j
  have v : -(κ/2)*(∑ i ∈ I,x i*x i) ≤ dot x (Δ.mulVec x) := by
    apply le_of_mul_le_mul_left _ (show 0 < (I.card:ℝ) by exact_mod_cast ne.card_pos)
    rw [eq]
    simp only [←mul_sum,←sum_div,sum_add_distrib,sum_const,nsmul_eq_mul] at w
    have f (i : Fin p) : x i*(I.card*x i) = (I.card:ℝ)*(x i*x i) := by ring
    simp only [f,←mul_sum] at w
    simp only [←mul_sum]
    linarith only [w]
  have z : ∑ i ∈ I,x i*x i ≤ dot x x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun i _ _ => mul_self_nonneg _)
  have p0 := pop_elliptic sp x
  unfold Δ at v
  rw [Matrix.sub_mulVec,dot_sym,dot_sub,dot_sym _ x,dot_sym _ x] at v
  linarith only [v,p0,mul_le_mul_of_nonneg_left z kp.le]

theorem full_pd (kp : 0 < κ) (sy : Q.IsHermitian) (el : elliptic Q κ) : Q.PosDef := by
  refine ⟨sy,?_⟩
  intro x hx
  have u : 0 < dot x x := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp hx
    exact sum_pos' (fun i _ => mul_self_nonneg _) ⟨i,mem_univ _,mul_self_pos.mpr h⟩
  exact (mul_pos kp u).trans_le (el x)

end Counts
end HD44.Six
