import SelfNormalized.Section837Chaos
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open EvenFit
variable {i j m : ℕ}
variable {u v w : Fin p → ℝ}
variable {G : Fin k → Fin p → ℝ} {Δ : Table k}
variable {J : Fin k → Fin p} {x : Rows n p}

structure PolyScale (R : ℝ) (n p k : ℕ) : Prop where
  lb : 2 ≤ R
  mc : momentCost ≤ R
  nn : (n:ℝ) ≤ R
  pp : (p:ℝ) ≤ R
  kk : (k:ℝ) ≤ R

theorem PolyScale.one (h : PolyScale R n p k) : 1 ≤ R := le_trans (by norm_num) h.lb
theorem PolyScale.pos (h : PolyScale R n p k) : 0 < R := zero_lt_one.trans_le h.one
theorem affine_sq (h : PolyScale R n p k)
    (gm : ∀ i a, Mag R 3 (G i a)) (dm : ∀ i j, Mag R 4 (Δ i j))
    (tm : Mag R 1 t) :
    Sq (fitStd p) (EvenFit.fitSigned G Δ t) (R^21) := by
  have q : Sq (fitStd p) (fun z => ∑ j,∑ l,Δ j l/2 * fitQuadratic (G j) (G l) z)
      (R^17) := sq_sum h.kk fun i => sq_sum h.kk fun j =>
    (quadratic_bound h.mc h.pp (gm i) (gm j)).scale (dm i j).half
  have g : Sq (fitStd p) (fun z => ∑ j,(-t*Δ j j/2)*fitLinear (G j) z)
      (R^13) := sq_sum h.kk fun i =>
    (linear_bound h.mc h.pp (gm i)).scale (tm.neg.times (dm i i)).half
  have f : Sq (fitStd p) (fun _ => 1) (R^19) := Sq.one.mono (one_le_pow₀ h.one)
  exact f.plus (q.plus (g.raise h.one (by decide : 13 ≤ 17)) h.lb) h.lb

theorem skew_sq (h : PolyScale R n p k)
    (gm : ∀ i a, Mag R 3 (G i a)) (tm : Mag R 1 t)
    {f : Fin k → ℝ} (fm : ∀ i,Mag R 3 (f i)) :
    Sq (fitStd p) (One.rowSkew G t f) (R^29) := by
  have d : ∀ j,Mag R 7 (One.fitDirection G f j) := directed h.kk gm fm
  have e : ∀ j,Mag R 11 (One.fitDirection G (One.squareDir t f) j) :=
    directed h.kk gm (fun i => tm.half.times (fm i).squared)
  have u := (cubic_bound h.mc h.pp d).scale (Mag.unit (R:=R) (by rw [abs_of_pos (by norm_num : (0:ℝ)<1/6)];norm_num : |(1:ℝ)/6| ≤ 1))
  have v := (quadratic_bound h.mc h.pp d e).scale (Mag.unit (R:=R)
    (by norm_num : |(-1:ℝ)| ≤ 1))
  exact u.plus (v.raise h.one (by decide : 23 ≤ 27)) h.lb

theorem fitted_sq (h : PolyScale R n p k)
    (gm : ∀ i a, Mag R 3 (G i a)) (dm : ∀ i j, Mag R 4 (Δ i j)) (tm : Mag R 1 t)
    (vm : ∀ i j,Mag R 3 (centeredDesign J x i j)) :
    Sq (fitStd p) (One.fitSigned G Δ t J x) (R^32) := by
  have a := affine_sq h gm dm tm
  have b := sq_sum h.nn (fun i => skew_sq h gm tm (vm i))
  exact (a.raise h.one (by decide : 21 ≤ 30)).plus b h.lb

def signedModel (G : Fin k → Fin p → ℝ) (Δ : Table k) (t : ℝ)
    (J : Fin k → Fin p) (x : Rows n p) (z : Fin n → Fin k → ℝ) (u : Fin p → ℝ) :=
  One.fitSigned G Δ t J x u + ∑ i,∑ j,∑ l,z i j*fitQuadratic (G j) (G l) u

theorem signed_sq (h : PolyScale R n p k)
    (gm : ∀ i a, Mag R 3 (G i a)) (dm : ∀ i j, Mag R 4 (Δ i j)) (tm : Mag R 1 t)
    (vm : ∀ i j,Mag R 3 (centeredDesign J x i j))
    {z : Fin n → Fin k → ℝ} (zm : ∀ i j, Mag R 8 (z i j)) :
    Sq (fitStd p) (signedModel G Δ t J x z) (R^34) := by
  have a := fitted_sq h gm dm tm vm
  have b : Sq (fitStd p) (fun u => ∑ i,∑ j,∑ l,z i j*fitQuadratic (G j) (G l) u)
      (R^22) := sq_sum h.nn fun i => sq_sum h.kk fun j => sq_sum h.kk fun l =>
    (quadratic_bound h.mc h.pp (gm j) (gm l)).scale (zm i j)
  exact a.plus (b.raise h.one (by decide : 22 ≤ 32)) h.lb
#print axioms signed_sq
end OrdinaryWildThreeHalves.Calibration.Endpoints
