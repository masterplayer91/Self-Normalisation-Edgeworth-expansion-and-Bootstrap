import SelfNormalized.Section839Hermite
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
set_option maxHeartbeats 4000000
variable {k n p:ℕ}
open Section811
theorem fit_three (i j l : Fin p) :
    FitRep (fitHerm (fitIndex i + fitIndex j + fitIndex l)) (fun z => z i*z j*z l) := by
  apply (fit_herm _ (fun _ => by
    simp only [Pi.add_apply,fitIndex]; split_ifs <;> decide)).congr
  intro z
  simp only [Pi.add_apply, pow_add, prod_mul_distrib,fit_index]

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

theorem fit_direction (D : Fin k → Vec p) (u : Vec k) (z : Fin p → ℂ) :
    fitEval (fitDirection D u) z = linearWave (fun j => fitEval (D j) z) u := by
  simp only [fitEval,fitDirection,linearWave,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem fit_square_direction (D : Fin k → Vec p) (t : ℝ) (u : Vec k) (z : Fin p → ℂ) :
    fitEval (fitDirection D (squareDir t u)) z =
      quadraticWave (fun j => fitEval (D j) z) t u := by
  rw [fit_direction]
  unfold linearWave quadraticWave squareDir
  exact sum_congr rfl fun j _ => by push_cast;ring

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

theorem fit_signed (D : Fin k → Vec p) (Δ : Table k) (t : ℝ) (J : Fin k → Fin p)
    (x : Rows n p) :
    FitRep (fitSigned D Δ t J x) (fun z =>
      1 + quad (fun j => fitEval (D j) z) t Δ + skewSum (fun j => fitEval (D j) z) t J x) :=
  (EvenFit.fit_signed D Δ t).add (FitRep.sum (fun i => row_skew D t (centeredDesign J x i)))


namespace Refit
variable (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k↪Fin p) (x:Rows n p) (t q α:ℝ)
theorem extra_eq (ν:ProbabilityMeasure ℝ) (a:Fin k→ℂ):
    extra P A J x q α a ν=
    ∑i,∑j,∑l,(coeff P A J x q α ν i j:ℂ)*(a j*a l):=by
  unfold extra zRow linearWave
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  rw [←mul_sum,←mul_sum]
  unfold coeff quadCoeff cubeCoeff
  push_cast;ring

theorem density_rep (ν:ProbabilityMeasure ℝ) (D:Fin k→Vec p):
    FitRep (density P A J x t q α ν D) (fun z=>
      let a:=fun j=>fitEval (D j) z
      (1+quad a t (raw J x-pop J P)+skewSum a t J x)+extra P A J x q α a ν):=by
  have r:=FitRep.sum (fun i=>FitRep.sum (fun j=>FitRep.sum (fun l=>
    (fit_quadratic (D j) (D l)).smul (coeff P A J x q α ν i j))))
  apply ((fit_signed D (raw J x-pop J P) t J x).add r).congr
  intro z
  dsimp only
  rw [extra_eq]

theorem density_transform (ν:ProbabilityMeasure ℝ) (D F:Fin k→Vec p)
    (diag:∀j,pop J P j j=1) (fac:∀j l,(∑i,F j i*F l i)=pop J P j l)
    (dual:∀i j,(∑l,D i l*F j l)=if i=j then 1 else 0) (a:Fin k→ℂ):
    (∫w,(density P A J x t q α ν D w:ℂ)*Complex.exp (∑j,a j*(fitFactor F w j:ℂ)) ∂fitStd p)=
    refitResponse P A J x t q α a ν:=by
  simp_rw [fit_phase_eq]
  rw [(density_rep P A J x t q α ν D).transform,fit_pull_core F _ fac,refitResponse,
    gaussian_eq _ _ _ diag]
  simp only [fit_pull_eval D F dual]
  ring
#print axioms density_transform
end Refit
end OrdinaryWildThreeHalves.EvenFit.One
