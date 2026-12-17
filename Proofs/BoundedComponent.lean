import EmpiricalCenteredBand
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TrueBoundedComponent
open EmpiricalTwoBands EmpiricalFrequency
def markFrac {n:ℕ} (M:Fin n→ℝ):ℝ:=(n:ℝ)⁻¹ * ∑i,M i
def cutAvg {n:ℕ}(M:Fin n→ℝ)(f:Fin n→ℂ):ℂ:=
   EmpiricalFrequency.average (fun i=>(1-(M i:ℂ))*f i) id / ((1-markFrac M:ℝ):ℂ)

theorem index_real (n:ℕ) [NeZero n] (f:Fin n→ℝ) :
    (∫ i,f i ∂indexLaw n)=markFrac f:=by
  unfold indexLaw markFrac
  rw [PMF.integral_eq_sum]
  simp [PMF.uniformOfFintype_apply,←Finset.mul_sum]

theorem fraction_concentration {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {n:ℕ} (np:0<n)(M:Ω→ℝ)(mm:Measurable M)(m0:∀x,0≤M x)(m1:∀x,M x≤1)
    (a e:ℝ)(exp:∫x,M x ∂μ ≤ a)(e0:0≤e)(e1:e≤1):
    (Measure.pi (fun _:Fin n=>μ)).real {x | a+e≤markFrac (fun i=>M (x i))}≤
      Real.exp (-(n:ℝ)*e^2/16):=by
  let g:=fun x=>M x - ∫y,M y ∂μ
  have iM:Integrable M μ:=(integrable_const (μ:=μ) (1:ℝ)).mono' mm.aestronglyMeasurable
    (ae_of_all _ fun x=>by simpa [Real.norm_eq_abs,abs_of_nonneg (m0 x)] using m1 x)
  have zm:0≤∫y,M y ∂μ:=integral_nonneg m0
  have mz:(∫y,M y ∂μ)≤1:=by simpa using integral_mono iM (integrable_const (1:ℝ)) m1
  have d:=bounded_sum_upper μ n g (mm.sub measurable_const)
    (fun x=>abs_le.mpr (by dsimp [g];constructor <;>linarith [m0 x,m1 x]))
    (by dsimp [g];rw [integral_sub iM (integrable_const _)];simp) e e0 e1
  apply le_trans (measureReal_mono _) d
  intro x hx
  have n':0<(n:ℝ):=by exact_mod_cast np
  change a+e≤(n:ℝ)⁻¹*∑i,M (x i) at hx
  have le:=mul_le_mul_of_nonneg_left hx n'.le
  rw [←mul_assoc,mul_inv_cancel₀ n'.ne',one_mul] at le
  change (n:ℝ)*e≤∑i,(M (x i)-∫y,M y ∂μ)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];nlinarith [mul_le_mul_of_nonneg_left exp n'.le]

/-- If only a fraction m of the empirical indices is marked, the characteristic
function of the normalized empirical law on unmarked indices differs from the
winsorized full empirical characteristic function by at most 2m, uniformly in
the frequency and in data-dependent unit phases at marked indices. -/
theorem normalize_kept {n:ℕ} (np:0<n)(M:Fin n→ℝ)(m0:∀i,0≤M i)(m1:∀i,M i≤1)
    (f:Fin n→ℂ)(uf:∀i,‖f i‖≤1)(q:ℂ)(uq:‖q‖≤1)(small:markFrac M<1):
    let g:=fun i=>(1-(M i:ℂ))*f i+(M i:ℂ)*q
    ‖cutAvg M f‖≤‖EmpiricalFrequency.average g id‖+2*markFrac M:=by
  intro g
  let a:=markFrac M
  have n':0<(n:ℝ):=by exact_mod_cast np
  have a0:0≤a:=by unfold a markFrac;exact mul_nonneg (inv_nonneg.mpr n'.le) (sum_nonneg (fun i _=>m0 i))
  have ap:0<1-a:=by dsimp [a];linarith
  have cnp:(n:ℂ)≠0:=by exact_mod_cast np.ne'
  have cap:((1-a:ℝ):ℂ)≠0:=by exact_mod_cast ap.ne'
  have mc:((a:ℝ):ℂ)=(n:ℂ)⁻¹*∑i,(M i:ℂ):=by dsimp [a,markFrac];push_cast;rfl
  have U:‖cutAvg M f‖≤1:=by
    rw [cutAvg,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ap,div_le_one ap]
    unfold EmpiricalFrequency.average
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr n'.le)).trans
    calc _≤(n:ℝ)⁻¹*∑i,(1-M i):=by
           gcongr with i
           rw [id_eq,norm_mul]
           have v:‖1-(M i:ℂ)‖=1-M i:=by simpa only [Complex.ofReal_sub,Complex.ofReal_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (m1 i))] using Complex.norm_real (1-M i)
           rw [v];exact mul_le_of_le_one_right (sub_nonneg.mpr (m1 i)) (uf i)
         _=1-a:=by rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];dsimp [a,markFrac];field_simp
  have repr:EmpiricalFrequency.average g id=((1-a:ℝ):ℂ)*cutAvg M f+(a:ℂ)*q:=by
    unfold EmpiricalFrequency.average cutAvg
    dsimp [g] at *
    simp only [sum_add_distrib,id_eq,←sum_mul]
    rw [mc]
    dsimp only [a]
    rw [←mul_div_assoc,mul_comm ((1-markFrac M:ℝ):ℂ) _,mul_div_cancel_right₀ _ cap]
    unfold EmpiricalFrequency.average;simp only [id_eq]
    ring
  have identity:cutAvg M f=EmpiricalFrequency.average g id+(a:ℂ)*(cutAvg M f-q):=by rw [repr];push_cast;ring
  calc ‖cutAvg M f‖≤‖EmpiricalFrequency.average g id‖+‖(a:ℂ)*(cutAvg M f-q)‖:=by
         conv_lhs=>rw [identity]
         exact norm_add_le ..
       _≤_:=by
         rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a0]
         have c:‖cutAvg M f-q‖≤2:=(norm_sub_le ..).trans (by linarith)
         nlinarith only [mul_le_mul_of_nonneg_left c a0]
end SelfNormalized.TrueBoundedComponent
