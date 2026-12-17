import CurveFirst
/-! Exact identification of a candidate expansion by dilation.
The power t^(s−1) clears inverse powers of t up to the retained order.
Higher positive powers, including those from the Newton weights, are allowed. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Dilation
open Specification Experiments MeasureTheory Real Filter Finset
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ : ℝ}

def stretch (s : ℕ) (f : ℕ → ℝ) (n j : ℕ) :=
  ((j+1:ℕ):ℝ)^(s-1) * f (n * (j+1)^2)

def Poly (s : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i : ℕ, fd (stretch s f n) (3*s) i = 0

theorem fd_add (a b : ℕ → ℝ) (r i : ℕ) :
    fd (fun j => a j + b j) r i = fd a r i + fd b r i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => simp only [fd, ih]; ring

theorem Poly.add {f g : ℕ → ℝ} (hf : Poly s f) (hg : Poly s g) :
    Poly s (fun n => f n + g n) := by
  intro n hn i
  have eq : stretch s (fun n => f n + g n) n =
      fun j => stretch s f n j + stretch s g n j := by funext j; simp [stretch,mul_add]
  rw [eq,fd_add,hf n hn,hg n hn,add_zero]

theorem Poly.sub {f g : ℕ → ℝ} (hf : Poly s f) (hg : Poly s g) :
    Poly s (fun n => f n - g n) := by
  intro n hn i
  have eq : stretch s (fun n => f n - g n) n =
      fun j => stretch s f n j - stretch s g n j := by funext j; simp [stretch,mul_sub]
  rw [eq,fd_sub,hf n hn,hg n hn,sub_zero]

theorem sum_poly (d : ℕ) (f : ℕ → ℕ → ℝ) (h : ∀ k < d, Poly s (f k)) :
    Poly s (fun n => ∑ k ∈ range d, f k n) := by
  intro n hn i
  have eq : stretch s (fun n => ∑ k ∈ range d, f k n) n =
      fun j => ∑ k ∈ range d, stretch s (f k) n j := by funext j; simp [stretch,mul_sum]
  rw [eq,fd_sum (fun k => stretch s (f k) n)]
  exact sum_eq_zero fun k hk => h k (mem_range.mp hk) n hn i

theorem fd_shift (a : ℕ → ℝ) (r i : ℕ) :
    fd (fun j => a (j+1)) r i = fd a r (i+1) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => rw [fd, ih, ih]; rfl

theorem poly_term (rs : r < s) {k : ℕ} (hk : k ≤ s-1 + 2*r) (c : ℝ) :
    Poly s (fun n => (n:ℝ)^r * (stepSize n ^ k * c)) := by
  intro n hn i
  let d := s-1+2*r-k
  have h (t : ℕ) (ht : 0 < t) : stepSize (n*t^2) = stepSize n / (t:ℝ) := by
    rw [stepSize, Nat.cast_mul, Nat.cast_pow, sqrt_mul (Nat.cast_nonneg _),
      sqrt_sq (Nat.cast_nonneg _), stepSize, div_eq_mul_inv, mul_inv]
  have eq : stretch s (fun n => (n:ℝ)^r * (stepSize n ^ k * c)) n =
      fun j : ℕ => ((j+1:ℕ):ℝ)^d * ((n:ℝ)^r * (stepSize n ^ k * c)) := by
    funext j
    dsimp only [stretch]
    rw [h (j+1) (by omega),Nat.cast_mul,Nat.cast_pow,mul_pow,← pow_mul,div_pow]
    have he : ((j+1:ℕ):ℝ)^(s-1) * ((j+1:ℕ):ℝ)^(2*r) =
        ((j+1:ℕ):ℝ)^d * ((j+1:ℕ):ℝ)^k := by
      rw [← pow_add,← pow_add,show d+k=s-1+2*r from Nat.sub_add_cancel hk]
    have hp : 0 < ((j+1:ℕ):ℝ) := by positivity
    calc
      _ = (((j+1:ℕ):ℝ)^(s-1) * ((j+1:ℕ):ℝ)^(2*r)) *
          ((n:ℝ)^r * (stepSize n ^ k * c)) / ((j+1:ℕ):ℝ)^k := by ring
      _ = _ := by rw [he]; field_simp; ring
  rw [eq,fd_shift (fun j : ℕ => (j:ℝ)^d * ((n:ℝ)^r * (stepSize n ^ k * c)))]
  exact fd_monomial _ d (by unfold d; omega) _ _

theorem poly_const (ss : 0 < s) (c : ℝ) : Poly s (fun _ => c) := by
  simpa using poly_term ss (k:=0) (Nat.zero_le _) c

theorem poly_expansion (ss : 0 < s) (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) : Poly s (fun n => expansion P A B s n) := by
  unfold expansion
  apply (poly_const ss (gaussianBoundary A B 0)).add
  apply sum_poly (s-1) (fun d n => stepSize n ^ (d+1) * signedCoefficient P A B s (d+1))
  intro d hd
  simpa using poly_term ss (k:=d+1) (by omega) (signedCoefficient P A B s (d+1))

def one (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p)) (s n : ℕ) :=
  (n:ℝ) * ((∑ r ∈ range (s+2), stepSize n ^ r * Curve.firstCoeff P A B r) -
    gaussianBoundary A B 0)

theorem poly_one (ss : 2 ≤ s) (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) : Poly s (one P A B s) := by
  unfold one
  simp only [mul_sub,mul_sum]
  apply Poly.sub
  · apply sum_poly (s+2) (fun k n => (n:ℝ) * (stepSize n ^ k * Curve.firstCoeff P A B k))
    intro k hk
    simpa using poly_term (show 1 < s from ss) (k:=k) (by omega) (Curve.firstCoeff P A B k)
  · simpa using poly_term (show 1 < s from ss) (k:=0) (Nat.zero_le _) (gaussianBoundary A B 0)

theorem fd_zero_of_tendsto {f : ℕ → ℝ} (d : ℕ) (hf : ∀ i, fd f d i = 0)
    (lim : Tendsto f atTop (𝓝 0)) : ∀ i, f i = 0 := by
  induction d generalizing f with
  | zero => exact hf
  | succ d ih =>
    have lt : Tendsto (fun i => f (i+1) - f i) atTop (𝓝 0) := by
      simpa only [Function.comp_def,sub_zero] using (lim.comp (tendsto_add_atTop_nat 1)).sub lim
    have he := ih (f:=fun i => f (i+1) - f i) (fun i => (fd_step f d i).symm.trans (hf i)) lt
    have hc : ∀ i, f i = f 0 := by
      intro i
      induction i with
      | zero => rfl
      | succ i hi => exact (sub_eq_zero.mp (he i)).trans hi
    have e : f 0 = 0 := tendsto_nhds_unique
      (show Tendsto f atTop (𝓝 (f 0)) from
        tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hc i).symm)) lim
    exact fun i => (hc i).trans e

theorem identify {f g : ℕ → ℝ} (hf : Poly s f) (hg : Poly s g)
    (lim : ∀ n : ℕ, 0 < n → Tendsto (stretch s (fun k => f k - g k) n) atTop (𝓝 0)) :
    ∀ n : ℕ, 0 < n → f n = g n := by
  intro n hn
  have h := fd_zero_of_tendsto (3*s) (hf.sub hg n hn) (lim n hn) 0
  simpa [stretch,sub_eq_zero] using h

end SelfNormalized.FixedEndpoint.Dilation
#print axioms SelfNormalized.FixedEndpoint.Dilation.identify
