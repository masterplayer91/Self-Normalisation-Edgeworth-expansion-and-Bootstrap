import SelfNormalized.Section819OneSkew
import SelfNormalized.Section817FitSigned

/-! Signed Gaussian law for the one-sided multiplier expansion. The three
indices may coincide. Adding multi-indices before evaluating the Hermite
polynomial implements all diagonal corrections. -/
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}
open Section811

theorem fit_three (i j l : Fin p) :
    FitRep (fitHerm (fitIndex i + fitIndex j + fitIndex l)) (fun z => z i*z j*z l) := by
  apply (fit_herm _ (fun _ => by
    simp only [Pi.add_apply,fitIndex]; split_ifs <;> decide)).congr
  intro z
  simp only [Pi.add_apply, pow_add, prod_mul_distrib,fit_index]

def fitCubic (u v r : Vec p) (w : Vec p) :=
  ∑ i, ∑ j, ∑ l,u i*v j*r l * fitHerm (fitIndex i + fitIndex j + fitIndex l) w

theorem fit_cubic (u v r : Vec p) :
    FitRep (fitCubic u v r) (fun z => fitEval u z * fitEval v z * fitEval r z) := by
  apply (FitRep.sum (fun i => FitRep.sum (fun j => FitRep.sum
    (fun l => (fit_three i j l).smul (u i*v j*r l))))).congr
  intro z
  unfold fitEval
  rw [sum_mul,sum_mul]
  apply sum_congr rfl
  intro i _
  conv_rhs => lhs; rw [mul_sum]
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro l _
  push_cast;ring

def fitDirection (D : Fin k → Vec p) (u : Vec k) : Vec p := fun i => ∑ j,u j*D j i

theorem fit_direction (D : Fin k → Vec p) (u : Vec k) (z : Fin p → ℂ) :
    fitEval (fitDirection D u) z = linearWave (fun j => fitEval (D j) z) u := by
  simp only [fitEval,fitDirection,linearWave,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

def squareDir (t : ℝ) (u : Vec k) : Vec k := fun j => t/2*(u j)^2

theorem fit_square_direction (D : Fin k → Vec p) (t : ℝ) (u : Vec k) (z : Fin p → ℂ) :
    fitEval (fitDirection D (squareDir t u)) z =
      quadraticWave (fun j => fitEval (D j) z) t u := by
  rw [fit_direction]
  unfold linearWave quadraticWave squareDir
  exact sum_congr rfl fun j _ => by push_cast;ring

def rowSkew (D : Fin k → Vec p) (t : ℝ) (u : Vec k) (w : Vec p) :=
  let a := fitDirection D u
  let b := fitDirection D (squareDir t u)
  (1/6)*fitCubic a a a w + (-1)*fitQuadratic a b w

theorem row_skew (D : Fin k → Vec p) (t : ℝ) (u : Vec k) :
    FitRep (rowSkew D t u) (fun z =>
      skew (linearWave (fun j => fitEval (D j) z) u)
        (quadraticWave (fun j => fitEval (D j) z) t u)) := by
  let a := fitDirection D u
  let b := fitDirection D (squareDir t u)
  apply (((fit_cubic a a a).smul (1/6)).add ((fit_quadratic a b).smul (-1))).congr
  intro z
  unfold a b skew
  rw [fit_square_direction,fit_direction]
  push_cast;ring

def fitSigned (D : Fin k → Vec p) (Δ : Table k) (t : ℝ) (J : Fin k → Fin p)
    (x : Rows n p) (w : Vec p) :=
  EvenFit.fitSigned D Δ t w + ∑ i, rowSkew D t (centeredDesign J x i) w

theorem fit_signed (D : Fin k → Vec p) (Δ : Table k) (t : ℝ) (J : Fin k → Fin p)
    (x : Rows n p) :
    FitRep (fitSigned D Δ t J x) (fun z =>
      1 + quad (fun j => fitEval (D j) z) t Δ + skewSum (fun j => fitEval (D j) z) t J x) :=
  (EvenFit.fit_signed D Δ t).add (FitRep.sum (fun i => row_skew D t (centeredDesign J x i)))

theorem fit_signed_response (D A : Fin k → Vec p) (R : Table k)
    (diag : ∀ j, R j j = 1) (fac : ∀ j l,(∑ i,A j i*A l i) = R j l)
    (dual : ∀ j l, (∑ i,D j i*A l i) = if j = l then 1 else 0)
    (a : Fin k → ℂ) (t : ℝ) (J : Fin k → Fin p) (x : Rows n p) :
    (∫ w, (fitSigned D (raw J x-R) t J x w:ℂ) * Complex.exp (∑ j,a j*(fitFactor A w j : ℂ))
      ∂fitStd p) = response a t R J x := by
  simp_rw [fit_phase_eq]
  rw [(fit_signed D _ t J x).transform,fit_pull_core A _ fac,response,gaussian_eq _ _ _ diag]
  simp_rw [fit_pull_eval D A dual,mul_comm]

theorem fit_cubic_mem (u v r : Vec p) :
    MemLp (fitCubic u v r) 2 (fitStd p) :=
  memLp_finset_sum _ (fun i _ => memLp_finset_sum _ (fun j _ => memLp_finset_sum _
    (fun l _ => (fit_hermite_mem (fitIndex i + fitIndex j + fitIndex l)).const_mul
      (u i*v j*r l))))

theorem fit_quadratic_mem (u v : Vec p) :
    MemLp (fitQuadratic u v) 2 (fitStd p) :=
  memLp_finset_sum _ (fun i _ => memLp_finset_sum _ (fun j _ =>
    (fit_hermite_mem (fitIndex i + fitIndex j)).const_mul (u i*v j)))

theorem row_skew_mem (D : Fin k → Vec p) (t : ℝ) (u : Vec k) :
    MemLp (rowSkew D t u) 2 (fitStd p) := by
  let a := fitDirection D u
  let b := fitDirection D (squareDir t u)
  exact ((fit_cubic_mem a a a).const_mul (1/6 : ℝ)).add
    ((fit_quadratic_mem a b).const_mul (-1:ℝ))

theorem fit_signed_mem (D : Fin k → Vec p) (Δ : Table k) (t : ℝ) (J : Fin k → Fin p)
    (x : Rows n p) : MemLp (fitSigned D Δ t J x) 2 (fitStd p) :=
  (EvenFit.fit_signed_mem D Δ t).add (memLp_finset_sum _
    (fun i _ => row_skew_mem D t (centeredDesign J x i)))

end OrdinaryWildThreeHalves.EvenFit.One
end
