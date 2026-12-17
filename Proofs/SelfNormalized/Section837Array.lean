import SelfNormalized.Section837Signed
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open WildOrthantGeometry (bil)
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {u : Fin k ↪ Fin p}
open EvenFit
variable {i : ℕ}
theorem Mag.shrink (h : Mag R i a) (d : 1 ≤ b) : Mag R i (a/b) := by
  rw [Mag,abs_div,abs_of_pos (zero_lt_one.trans_le d)]
  exact (div_le_self (abs_nonneg _) d).trans h

theorem entry_bound [NeZero n] (sc : PolyScale R n p k)
    (dd : 1 ≤ D) (fit : admissibleFit x y D B)
    (br : fourthFactor B ≤ R) (j : Fin p) (tj : colRisk D x j ≤ 1)
    (i : Fin n) : Mag R 1 (y i j) := by
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have rf : 0 ≤ rowFourth x j := by unfold rowFourth;positivity
  have u : D^3/(n:ℝ)^2*rowFourth x j ≤ 1 := by
    have dp := zero_lt_one.trans_le dd
    exact le_trans (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ D^3/n)) tj
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul] at u
  have sn : rowFourth x j ≤ R^2 := by
    exact ((le_mul_of_one_le_left rf (one_le_pow₀ dd)).trans u).trans
      (pow_le_pow_left₀ np.le sc.nn _)
  have a : (y i j)^4 ≤ R^4 := by
    refine le_trans ((single_le_sum (s:=univ) (f:=fun e => (y e j)^4)
      (fun _ _ => by positivity) (mem_univ i)).trans (raw_four fit j)) ?_
    exact (mul_le_mul br sn rf sc.pos.le).trans
      ((show R*R^2 = R^3 by ring).le.trans (pow_le_pow_right₀ sc.one (by decide)))
  apply Mag.first
  by_contra! h
  have g := pow_lt_pow_left₀ h sc.pos.le (by decide : (4:ℕ) ≠ 0)
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,pow_mul,sq_abs,←pow_mul,←pow_mul] at g
  exact (not_lt.mpr a) g

theorem centered_bound [NeZero n] (sc : PolyScale R n p k)
    (raw : ∀ i j,Mag R 1 (y i (u j))) (i : Fin n) (j : Fin k) :
    Mag R 3 (centeredDesign u y i j) := by
  have no : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have avg := (mag_sum (fun l => raw l j) sc.nn).shrink no
  have v := ((raw i j).raise sc.one (by decide : 1 ≤ 2)).plus avg.neg sc.lb
  unfold centeredDesign
  rw [sub_eq_add_neg]
  exact v.shrink (Real.one_le_sqrt.mpr no)

theorem delta_bound [NeZero n] (sc : PolyScale R n p k)
    (raw : ∀ i j,Mag R 1 (y i (u j)))
    (fac : ∀ i j, (∑ r,F i r*F j r)=correl P i j)
    (unit : ∀ i j, |F i j| ≤ 1) (i j : Fin k) :
    Mag R 4 ((EvenFit.raw u y - EvenFit.pop u P) i j) := by
  have no : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have f := (mag_sum (fun a => (raw a i).times (raw a j)) sc.nn).shrink no
  have g := mag_sum (fun b => (Mag.unit (R:=R) (unit (u i) b)).times
    (Mag.unit (unit (u j) b))) sc.pp
  rw [fac] at g
  change Mag R 4 ((∑ a,y a (u i)*y a (u j))/n - correl P (u i) (u j))
  rw [sub_eq_add_neg]
  exact f.plus ((g.raise sc.one (by decide : 1+(0+0) ≤ 3)).neg) sc.lb
#print axioms entry_bound
#print axioms centered_bound
#print axioms delta_bound
end OrdinaryWildThreeHalves.Calibration.Endpoints
