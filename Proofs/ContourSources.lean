import ContourGeometry

noncomputable section
open MeasureTheory Set Real
open scoped BigOperators
namespace SelfNormalized.CutProjection
open Specification ProjectionDisk EndpointVariance Experiments
variable {k p :ℕ}

/-- An ambient loading supported on one physical coordinate. -/
def coordinateLoad (j : Fin p) (r:ℝ) (i:Fin p) :ℝ := if j=i then r else 0

theorem coord_mass (J:Finset (Fin p)) (j:Fin p) (a:ℝ) :
    sourceMass J (fun i=>(coordinateLoad j a i:ℂ)) ≤ |a| := by
  classical
  unfold sourceMass coordinateLoad
  have nr (i:Fin p) : ‖((if j=i then a else 0:ℝ):ℂ)‖=(if j=i then |a| else 0) := by
    split_ifs <;> simp [Complex.norm_real,Real.norm_eq_abs]
  simp_rw [nr]; by_cases hj:j∈J <;> simp [hj]

theorem contraction_mass (J:Finset (Fin p)) (z:Fin k→ℂ) (Q:Fin k→Fin p→ℝ) (e:Fin k→ℝ)
    (bound : ∀ i, sourceMass J (fun j=>(Q i j:ℂ))≤e i) :
    sourceMass J (contractedSource z Q) ≤ ∑i, ‖z i‖*e i := by
  unfold sourceMass contractedSource
  calc _ ≤ ∑j∈J,∑i,‖z i‖*‖(Q i j:ℂ)‖ := by
            apply Finset.sum_le_sum;intro j _
            simpa only [norm_mul] using norm_sum_le (Finset.univ:Finset (Fin k)) (fun i=>z i*(Q i j:ℂ))
       _ = ∑i,‖z i‖*sourceMass J (fun j=>(Q i j:ℂ)) := by
            rw [Finset.sum_comm];simp only [sourceMass,Finset.mul_sum]
       _ ≤ _ := Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (bound i) (norm_nonneg _)

theorem real_source_offset (J:Finset (Fin p)) (b:Fin p→ℂ) (e:Fin p→ℝ) :
    sourceMass J (fun i=>(((b i).re+e i:ℝ):ℂ)) ≤ sourceMass J b+ sourceMass J (fun i=>(e i:ℂ)) := by
  unfold sourceMass;rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum;intro j _
  simp only [Complex.norm_real,Real.norm_eq_abs]
  exact (abs_add_le ..).trans (add_le_add_right (Complex.abs_re_le_norm _) _)

def loadingN (j:Fin k→Fin p) (sgn:Fin k→ℝ) (h:ℝ) (i:Fin k) := coordinateLoad (j i) (sgn i*h)
def loadingS (j:Fin k→Fin p) (h:ℝ) (i:Fin k) := coordinateLoad (j i) (h^2)
def loadingT (j:Fin k→Fin p) (t:Fin k→ℝ) (h:ℝ) (i:Fin k) := coordinateLoad (j i) (-t i*h^2/2)

set_option maxHeartbeats 600000 in
/-- Direct load budget at the actual clipping, numerator-tilt and square-mark directions.
All three estimates of paper_capped_transform are obtained from the two contour norms. -/
theorem physical_source_budgets (J:Finset (Fin p)) (j:Fin k→Fin p) (sgn t:Fin k→ℝ)
    (signs:∀i,|sgn i|≤1) (z:Fin k→ℂ) {h Q T L :ℝ} (hh:0≤h) (hL:0≤L)
    (bz:(∑i,‖z i‖)≤Q) (bt:(∑i,‖z i*(t i:ℂ)‖)≤T) :
    let b:=contractedSource z (loadingT j t h)
    let d:=loadingS j h
    sourceMass J (contractedSource z (loadingN j sgn h)) ≤ h*Q ∧
    (∀src:Fin k→ℂ,(∑ i,‖src i‖)≤L →
      sourceMass J (scatterSource b (fun i l=>(d i l:ℂ)) src)≤h^2*(T/2+L)) ∧
    (∀e:Fin p→ℝ, (e=0 ∨ ∃ i u,(u=L ∨ u= -L) ∧ e=fun l=>u*d i l) →
      sourceMass J (fun i=>(((b i).re+e i:ℝ):ℂ))≤h^2*(T/2+L)) := by
  intro b d
  have dd (i:Fin k) : sourceMass J (fun l=>(d i l:ℂ))≤h^2 := by
    exact (coord_mass J (j i) (h^2)).trans_eq (abs_of_nonneg (sq_nonneg h))
  have bbase : sourceMass J b≤T*(h^2/2) := by
    calc _ ≤ ∑i,‖z i‖*(|t i| *(h^2/2)) := by
                apply contraction_mass J z (loadingT j t h);intro i
                apply (coord_mass J (j i) (-t i*h^2/2)).trans_eq
                rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg h),abs_of_pos (by norm_num : (0:ℝ)<2)]
                ring
         _ = (∑i,‖z i*(t i:ℂ)‖)*(h^2/2) := by
                simp only [Finset.sum_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
         _ ≤ _ := mul_le_mul_of_nonneg_right bt (by positivity)
  refine ⟨?_,?_,?_⟩
  · calc _ ≤ ∑i,‖z i‖*h := by
               apply contraction_mass J z (loadingN j sgn h);intro i
               apply (coord_mass J (j i) (sgn i*h)).trans
               rw [abs_mul, abs_of_nonneg hh];simpa using mul_le_mul_of_nonneg_right (signs i) hh
         _ = (∑i,‖z i‖)*h := by rw [Finset.sum_mul]
         _ ≤ h*Q := by rw [mul_comm h Q];exact mul_le_mul_of_nonneg_right bz hh
  · intro src sm
    exact (scatter_mass_le J b _ src dd).trans ((add_le_add bbase (mul_le_mul_of_nonneg_right sm (sq_nonneg h))).trans_eq (by ring))
  · intro e he
    have em : sourceMass J (fun i=>(e i:ℂ))≤L*h^2 := by
      rcases he with rfl | ⟨i,u,hu,rfl⟩
      · simpa [sourceMass] using mul_nonneg hL (sq_nonneg h)
      · have au : |u|=L := by rcases hu with rfl|rfl <;> simp [abs_of_nonneg hL]
        unfold sourceMass; simp only [Complex.norm_real,Real.norm_eq_abs,abs_mul,←Finset.mul_sum,au]
        apply mul_le_mul_of_nonneg_left _ hL
        simpa [sourceMass,Complex.norm_real,Real.norm_eq_abs] using dd i
    exact (real_source_offset J b e).trans ((add_le_add bbase em).trans_eq (by ring))

end SelfNormalized.CutProjection
