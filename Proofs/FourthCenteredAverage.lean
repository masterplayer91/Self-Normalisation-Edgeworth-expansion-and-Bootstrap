import PrepivotQuarticWindows
import FourthScatterEvent
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalMoments

/-- Exact moments of a bounded centered scalar iid sum. The fourth moment has
only the single-index term and the three pair contractions. -/
theorem iid_fourth_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → ℝ) (mg : Measurable g) {B : ℝ} (bd : ∀ᵐ z ∂μ, |g z| ≤ B)
    (zero : (∫ z,g z ∂μ)=0) (n : ℕ) :
    let Q := Measure.pi (fun _ : Fin n => μ)
    let S := fun x : Fin n → Ω => ∑ i,g (x i)
    Integrable (fun x => S x ^ 4) Q ∧
    (∫ x,S x ^ 4 ∂Q) = (n:ℝ)*(∫ z,g z ^ 4 ∂μ) +
      3*(n:ℝ)*((n:ℝ)-1)*(∫ z,g z ^ 2 ∂μ)^2 := by
  intro Q S
  let f := fun (i : Fin n) (x : Fin n → Ω) => g (x i)
  let s := fun (I : Finset (Fin n)) (x : Fin n → Ω) => ∑ i ∈ I,f i x
  have fm (i) : Measurable (f i) := mg.comp (measurable_pi_apply i)
  have sm (I) : Measurable (s I) := Finset.measurable_sum _ fun i _=>fm i
  have pres (i : Fin n) := projection_preserves (n:=n) μ i
  have ind0 : iIndepFun (fun (i : Fin n) (x : Fin n → Ω) => x i) Q := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)).2
    change Q.map id = Measure.pi _
    rw [Measure.map_id]
    unfold Q;congr 1;funext i; exact (pres i).map_eq.symm
  have ind : iIndepFun f Q := ind0.comp (fun _ => g) (fun _ => mg)
  have each (i : Fin n) : ∀ᵐ x ∂Q, |f i x| ≤ B := (pres i).quasiMeasurePreserving.ae bd
  have all : ∀ᵐ x ∂Q,∀ i, |f i x|≤B := ae_all_iff.mpr each
  have scaled (I : Finset (Fin n)) : ∀ᵐ x ∂Q, |s I x| ≤ I.card*B := by
    filter_upwards [all] with x hx
    exact (Finset.abs_sum_le_sum_abs ..).trans (by simpa using Finset.sum_le_sum (s:=I) (fun i _ => hx i))
  have term (I : Finset (Fin n)) (i : Fin n) (a b : ℕ) :
      Integrable (fun x => s I x^a * f i x^b) Q := by
    apply (integrable_const ((I.card*B)^a*B^b)).mono' ((sm I).pow_const a |>.mul ((fm i).pow_const b)).aestronglyMeasurable
    filter_upwards [scaled I,each i] with x sx fx
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) sx _) (pow_le_pow_left₀ (abs_nonneg _) fx _) (by positivity) (pow_nonneg ((abs_nonneg _).trans sx) _)
  have si (I : Finset (Fin n)) (k : ℕ) : Integrable (fun x=>s I x^k) Q := by
    apply (integrable_const ((I.card*B)^k)).mono' ((sm I).pow_const k).aestronglyMeasurable
    filter_upwards [scaled I] with x sx
    rw [Real.norm_eq_abs,abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) sx k
  have calcint (i : Fin n) (k : ℕ) : (∫x,f i x^k ∂Q)=(∫z,g z^k ∂μ) := by
    have h:=integral_map (μ:=Q) (measurable_pi_apply i).aemeasurable (mg.pow_const k).aestronglyMeasurable
    rw [(pres i).map_eq] at h;exact h.symm
  have mix (I : Finset (Fin n)) (i : Fin n) (hi : i ∉ I) (a b : ℕ) :
      (∫ x,s I x^a*f i x^b ∂Q)=(∫x,s I x^a ∂Q)*(∫z,g z^b ∂μ) := by
    have h : IndepFun (s I) (f i) Q := by
      have eqfs : s I = ∑ j ∈ I, f j := by ext x; simp [s]
      rw [eqfs];exact ind.indepFun_finset_sum_of_not_mem fm hi
    have h' := (h.comp (measurable_id.pow_const a) (measurable_id.pow_const b)).integral_mul'
      ((sm I).pow_const a).aestronglyMeasurable ((fm i).pow_const b).aestronglyMeasurable
    exact h'.trans (congrArg (fun z => (∫ x,s I x^a ∂Q)*z) (calcint i b))
  let V := ∫z,g z^2 ∂μ
  let T := ∫z,g z^4 ∂μ
  have moments (I : Finset (Fin n)) : (∫x,s I x ∂Q)=0 ∧
      (∫x,s I x^2 ∂Q)=I.card*V ∧
      (∫x,s I x^4 ∂Q)=I.card*T+3*(I.card:ℝ)*(I.card-1)*V^2 := by
    induction I using Finset.induction_on with
    | empty => simp [s]
    | @insert i I hi ih =>
      have eq (x) : s (insert i I) x = s I x + f i x := by simp only [s,sum_insert hi];ring
      have e1 : (∫x,f i x ∂Q)=0 := by simpa only [pow_one,zero] using calcint i 1
      have fi (k:ℕ) : Integrable (fun x=>f i x^k) Q := by simpa only [pow_zero,one_mul] using term I i 0 k
      have sumOne : (∫x,s (insert i I) x ∂Q)=0 := by
        simp_rw [eq];rw [integral_add (by simpa using si I 1) (by simpa using fi 1),ih.1,e1,add_zero]
      have mix0(a) : (∫ x,s I x^a*f i x ∂Q)=0 := by simpa only [pow_one,zero,mul_zero] using mix I i hi a 1
      have mix1(b) : (∫ x,s I x*f i x^b ∂Q)=0 := by simpa only [pow_one,ih.1,zero_mul] using mix I i hi 1 b
      have h2(x) : s (insert i I) x^2=s I x^2+f i x^2+2*(s I x^1*f i x^1) := by rw [eq];ring
      have h4(x) : s (insert i I) x^4=s I x^4+f i x^4+4*(s I x^3*f i x^1)+
          6*(s I x^2*f i x^2)+4*(s I x^1*f i x^3) := by rw [eq];ring
      have simp2 : (∫x,s (insert i I) x^2 ∂Q)=(I.card:ℝ)*V+V := by
        simp_rw [h2]
        have e := integral_add ((si I 2).add (fi 2)) ((term I i 1 1).const_mul (2:ℝ))
        simp only [Pi.add_apply] at e
        rw [e,integral_add (si I 2) (fi 2),integral_const_mul,ih.2.1,calcint i 2]
        have z := mix0 1
        simp only [pow_one] at z
        simp [z,V]
      have simp4 : (∫x,s (insert i I) x^4 ∂Q)=(I.card:ℝ)*T+3*(I.card:ℝ)*(I.card-1)*V^2+T+6*(I.card:ℝ)*V^2 := by
        simp_rw [h4]
        have a₄ := integral_add ((((si I 4).add (fi 4)).add ((term I i 3 1).const_mul (4:ℝ))).add ((term I i 2 2).const_mul (6:ℝ))) ((term I i 1 3).const_mul (4:ℝ))
        have a₃ := integral_add (((si I 4).add (fi 4)).add ((term I i 3 1).const_mul (4:ℝ))) ((term I i 2 2).const_mul (6:ℝ))
        have a₂ := integral_add ((si I 4).add (fi 4)) ((term I i 3 1).const_mul (4:ℝ))
        simp only [Pi.add_apply] at a₂ a₃ a₄
        rw [a₄,a₃,a₂,integral_add (si I 4) (fi 4)]
        simp_rw [integral_const_mul,pow_one]
        rw [mix0,mix1,mix I i hi 2 2,ih.2.1,ih.2.2,calcint i 4]
        dsimp only [T,V];ring
      exact ⟨sumOne,by rw [simp2,card_insert_of_not_mem hi,Nat.cast_add_one];ring,
         by rw [simp4,card_insert_of_not_mem hi,Nat.cast_add_one];ring⟩
  exact ⟨si univ 4,by simpa [S,s,f,T,V,Fintype.card_fin] using (moments univ).2.2⟩

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.iid_fourth_sum
