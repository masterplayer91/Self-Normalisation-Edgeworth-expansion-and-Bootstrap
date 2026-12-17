import SelfNormalized.Section819RefitBase
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip EvenFit
set_option maxHeartbeats 1800000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U:ℝ}

theorem refit_mean_charge [NeZero n] (wt:weightClass ν B)
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (J:Fin k→Fin p) (j:Fin k):
    Charge ((sample P n).prod (sample ν n)) (fun z=>(av J (resample z.1 z.2) j)^2)
      (1/(n:ℝ)):=by
  let μ:=(sample P n).prod (sample ν n)
  let G:=fun z:Rows n p × Vec n=>(av J (resample z.1 z.2) j)^2
  have gm:Measurable G:=by unfold G av resample;fun_prop
  have gn:∀z,0≤G z:=fun _=>sq_nonneg _
  have gi:Integrable G μ:=((integrable_const (1:ℝ)).add (refit_fourth wt data J).int).mono'
    gm.aestronglyMeasurable (ae_of_all _ fun z=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (gn z)];exact mean_by_fourth _ _ _)
  refine ⟨gm,gn,gi,?_⟩
  let f:=fun (i:Fin n) (x:Rows n p)=>x i (J j)^2
  have fm:Measurable (fun v:Vec p=>v (J j)^2):=by fun_prop
  have fi(i:Fin n):Integrable (f i) (sample P n):=
    ((sample_row_preserving P i).integrable_comp fm.aestronglyMeasurable).mpr (sqint data _)
  have fe(i:Fin n):(∫x,f i x ∂sample P n)=1:=by
    have h:=integral_map (μ:=sample P n) (show AEMeasurable (fun x:Rows n p=>x i) (sample P n)
      from (measurable_pi_apply _).aemeasurable) fm.aestronglyMeasurable
    rw [(sample_row_preserving P i).map_eq] at h
    exact h.symm.trans (data.1 (J j)).2.1
  have H:Integrable (fun x=> (∑i,f i x)/(n:ℝ)^2) (sample P n):=
    (integrable_finset_sum _ (fun i _=>fi i)).div_const _
  rw [integral_prod G gi]
  apply (integral_mono gi.integral_prod_left H (fun x=>conditional_av wt x J j)).trans
  rw [integral_div,integral_finset_sum _ (fun i _=>fi i)]
  simp only [fe,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  exact le_of_eq (by field_simp;ring)

/-- Raw fourth and squared-mean charges for the actual centered wild sample.
Both bounds integrate over the original sample and its wild weights. -/
theorem refit_means (wt:weightClass ν B) (mn:0≤M):
    ∃C:ℝ, 0<C ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)),
    dataClass P M κ U → ∀(k:ℕ) (J:Fin k→Fin p),
    Charge ((sample P n).prod (sample ν n)) (fun z=>blockFourth J (resample z.1 z.2)) (k*C) ∧
    ∀j, Charge ((sample P n).prod (sample ν n)) (fun z=> (av J (resample z.1 z.2) j)^2) (C/n):=by
  refine ⟨1+16*B^4*M,by positivity,?_⟩
  intro n p _ _ P data k J
  have h:=refit_fourth (n:=n) wt data J
  refine ⟨⟨h.meas,h.nn,h.int,h.est.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg _))⟩,?_⟩
  intro j
  have a:=refit_mean_charge (n:=n) wt data J j
  exact ⟨a.meas,a.nn,a.int,a.est.trans (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _))⟩

end OrdinaryWildThreeHalves.EvenFit.One
