import Wild42Support
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
structure Sq (μ : Measure Ω) (f : Ω → ℝ) (C : ℝ) : Prop where
  pos : 0 ≤ C
  mem : MemLp f 2 μ
  bound : (∫ x, f x ^2 ∂μ) ≤ C^2

theorem Sq.mono (h : Sq μ f A) (v : A ≤ B) : Sq μ f B :=
  ⟨h.pos.trans v,h.mem,h.bound.trans (pow_le_pow_left₀ h.pos v _)⟩

theorem Sq.one [IsProbabilityMeasure μ] : Sq μ (fun _ => 1) 1 :=
  ⟨zero_le_one,memLp_const 1,by simp⟩

theorem Sq.smul (h : Sq μ f A) (w : |a| ≤ b) : Sq μ (fun z => a*f z) (b*A) := by
  have bn := (abs_nonneg _).trans w
  refine ⟨mul_nonneg bn h.pos,h.mem.const_mul a,?_⟩
  simp_rw [mul_pow,integral_const_mul]
  rw [←sq_abs]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) w _) h.bound
    (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)

theorem Sq.add (u : Sq μ f A) (v : Sq μ g B) :
    Sq μ (fun z => f z+g z) (2*(A+B)) := by
  have an := u.pos
  have bn := v.pos
  have fi := u.mem.integrable_sq
  have gi := v.mem.integrable_sq
  have add : MemLp (fun z => f z+g z) 2 μ := u.mem.add v.mem
  refine ⟨by positivity,add,?_⟩
  have s (z) : (f z+g z)^2 ≤ 2*(f z^2+g z^2) := by linarith only [sq_nonneg (f z-g z)]
  refine (integral_mono add.integrable_sq ((fi.add gi).const_mul 2) s).trans ?_
  simp only [Pi.add_apply,integral_const_mul,integral_add fi gi]
  nlinarith only [u.bound,v.bound,mul_nonneg an bn,sq_nonneg A,sq_nonneg B]

theorem Sq.sum {m : ℕ} {F : Fin m → Ω → ℝ} (h : ∀ i,Sq μ (F i) A)
    (an : 0 ≤ A) (size : (m:ℝ) ≤ B) :
    Sq μ (fun z => ∑ i,F i z) (B*A) := by
  have mm : MemLp (fun z => ∑ i,F i z) 2 μ := memLp_finset_sum _ (fun i _ => (h i).mem)
  have nn := Nat.cast_nonneg (α:=ℝ) m
  refine Sq.mono (A:=(m:ℝ)*A) ⟨by positivity,mm,?_⟩ (mul_le_mul_of_nonneg_right size an)
  have fi : ∀ i ∈ (univ : Finset (Fin m)), Integrable (fun z => F i z ^ 2) μ :=
    fun i _ => (h i).mem.integrable_sq
  have ii : Integrable (fun z => ∑ i,F i z ^2) μ := integrable_finset_sum _ fi
  have point (z) : (∑ i,F i z)^2 ≤ (m:ℝ)*∑ i,F i z ^2 := by
    simpa using (sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun i => F i z))
  refine (integral_mono mm.integrable_sq (ii.const_mul (m:ℝ)) point).trans ?_
  rw [integral_const_mul,integral_finset_sum _ fi]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun i _ => (h i).bound)) nn).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)
#print axioms Sq.sum
end OrdinaryWildThreeHalves.Calibration.Endpoints
