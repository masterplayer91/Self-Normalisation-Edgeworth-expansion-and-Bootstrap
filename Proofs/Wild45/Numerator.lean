import Wild45.Signed
import Wild45.Levels
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}


def numer (z : Fin n → ℝ) := (∑ j, z j) / √(n:ℝ)

theorem num_law (np : 0 < n) : MeasurePreserving numer (gaussianColumn n) N01 := by
  have m : Measurable (numer (n:=n)) := by unfold numer; fun_prop
  refine ⟨m, Measure.ext_of_charFun ?_⟩
  funext t
  let c := t/√(n:ℝ)
  have i := independent_phases (fun _ : Fin n => N01) (fun _ z => c*z)
  have e (z : Fin n → ℝ) : (∑ j, c*z j) = t * numer z := by
    rw [←mul_sum];unfold c numer;ring
  simp_rw [e] at i
  have p : phi N01 (fun z => c*z) = Complex.exp (-(c:ℂ)^2/2) := by
    have h := charFun_gaussianReal (μ:=0) (v:=1) c
    rw [charFun_apply_real] at h
    simpa [phi,N01,neg_div] using h
  rw [prod_const,card_univ,Fintype.card_fin,p,←Complex.exp_nat_mul] at i
  have np' : 0 < (n:ℝ) := by positivity
  have eq : (n:ℂ) * (-(c:ℂ)^2 / 2) = -(t:ℂ)^2/2 := by
    have e : (n:ℝ) * (-(c:ℝ)^2 / 2) = -(t:ℝ)^2/2 := by
      unfold c
      rw [div_pow,Real.sq_sqrt np'.le]
      field_simp
      ring
    exact_mod_cast e
  rw [eq] at i
  rw [charFun_apply_real,integral_map m.aemeasurable
    (by fun_prop : Measurable (fun z : ℝ => Complex.exp (t * (z:ℂ) * Complex.I))).aestronglyMeasurable]
  rw [charFun_gaussianReal]
  simpa [phi,N01,neg_div] using i

theorem num_identity (z : Fin n → ℝ) (i : Fin n) (u : ℝ) :
    (∑ j, spike (amplitude u n) i z j 0) / √(n:ℝ) = numer z + u := by
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  simp only [spike,sum_add_distrib,sum_ite_eq',mem_univ,if_true,amplitude,add_div,numer]
  rw [mul_div_cancel_right₀ _ (by positivity)]

theorem scalar_score (T : Target) (z : Fin n → ℝ) (i : Fin n) (u : ℝ) :
    maximum T (spike (amplitude u n) i z) =
      coordScore T ((numer z + u)/√((∑ j, (spike (amplitude u n) i z j 0)^2) / (n:ℝ))) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have un : (univ : Finset (Fin 1)) = {0} := by ext j; simp [Subsingleton.elim j 0]
  simp only [maximum,un,sup'_singleton]
  rw [component,columnNorm,←num_identity z i u,
    Real.sqrt_div (by positivity), div_div_div_cancel_right₀ (by positivity)]

theorem transformCDF (T : Target) (u y : ℝ) (hy : T = .absolute → 0 ≤ y) :
    N01.real {z | coordScore T (z+u) ≤ y} =
      match T with
      | .upper => Φ (y-u)
      | .absolute => Φ (y-u)+Φ (y+u)-1 := by
  cases T with
  | upper =>
    rw [show {z | coordScore Target.upper (z+u) ≤ y} = Set.Iic (y-u) by
      ext; simp [coordScore,le_sub_iff_add_le]]
    rfl
  | absolute =>
    have hy := hy rfl
    have eq : N01.real (Set.Ici (-(y+u))) = N01.real (Set.Iic (y+u)) := by
      have re : N01.map (fun z => -z) = N01 := by simpa [N01] using reflected 0
      have me := map_measureReal_apply (μ:=N01) (by fun_prop : Measurable (fun z : ℝ => -z))
        (measurableSet_Iic (a:=y+u))
      rw [re, show (fun z : ℝ => -z) ⁻¹' Set.Iic (y+u) = Set.Ici (-(y+u)) by
        ext z; simp only [Set.mem_preimage,Set.mem_Iic,Set.mem_Ici]
        constructor <;> intro h <;> linarith] at me
      exact me.symm
    have un : Set.Iic (y-u) ∪ Set.Ici (-(y+u)) = (Set.univ : Set ℝ) := by
      ext z
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true]
      by_cases h : z ≤ y-u
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have v : Set.Iic (y-u) ∩ Set.Ici (-(y+u)) =
        {z | coordScore Target.absolute (z+u) ≤ y} := by
      ext z
      simp only [Set.mem_inter_iff,Set.mem_Iic,Set.mem_Ici,Set.mem_setOf_eq,coordScore,abs_le]
      constructor <;> intro h <;> constructor <;> linarith
    have e := measureReal_union_add_inter (μ:=N01) (s:=Set.Iic (y-u))
      (measurableSet_Ici (a:=-(y+u)))
    rw [un,v,show N01.real Set.univ = 1 by simp,eq] at e
    change N01.real {z | coordScore Target.absolute (z+u) ≤ y} =
      N01.real (Set.Iic (y-u)) + N01.real (Set.Iic (y+u)) - 1
    linarith

end Wild45
#print axioms Wild45.num_law
#print axioms Wild45.scalar_score
#print axioms Wild45.transformCDF
