import EmpiricalMomentKernel
import BoundedComponent
open MeasureTheory Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification
/-- Sum of the coordinate absolute r-th empirical moments. -/
def samplePower {n p} (x:Rows n p) (r:ℕ):ℝ:=(∑ i,∑ j,|x i j|^r)/(n:ℝ)

theorem samplePower_center {n p} [NeZero n] (x:Rows n p) :
    samplePower (centered x) 6≤128*samplePower x 6:=by
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos n)
  let m:=fun j=>(∑i,x i j)/(n:ℝ)
  have mp(j:Fin p):|m j|^6≤(∑i,|x i j|^6)/(n:ℝ):=by
    have q:=Real.pow_arith_mean_le_arith_mean_pow_of_even Finset.univ (fun _:Fin n=>(n:ℝ)⁻¹)
      (fun i=>x i j) (fun _ _=>by positivity) (by simp [np.ne']) (by decide : Even 6)
    have e(t:ℝ):|t|^6=t^6:=(show Even 6 by decide).pow_abs _
    simp_rw [e]
    simp only [←Finset.mul_sum] at q
    simpa only [m,div_eq_inv_mul] using q
  have pt(i:Fin n)(j:Fin p):|centered x i j|^6≤64*(|x i j|^6+|m j|^6):=by
    have h:|centered x i j|≤2*max |x i j| |m j|:=by
      change |x i j-m j|≤_
      linarith only [abs_sub (x i j) (m j),le_max_left |x i j| |m j|,le_max_right |x i j| |m j|]
    have q:=pow_le_pow_left₀ (abs_nonneg _) h 6
    rw [mul_pow] at q
    have m6:max |x i j| |m j| ^ 6≤|x i j|^6+|m j|^6:=by
      rcases le_total |x i j| |m j| with le|ge
      · rw [max_eq_right le];exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left ge];exact le_add_of_nonneg_right (by positivity)
    nlinarith only [q,m6]
  have ds(j:Fin p):(n:ℝ)*|m j|^6≤∑i,|x i j|^6:=by
    have e:=(le_div_iff₀ np).1 (mp j);linarith only [e,mul_comm (n:ℝ) (|m j|^6)]
  have mean: (∑ i:Fin n,∑ j:Fin p,|m j|^6)≤∑i,∑ j,|x i j|^6:=by
    rw [Finset.sum_comm (f:=fun _ j=>|m j|^6),Finset.sum_comm (f:=fun i j=>|x i j|^6)]
    exact Finset.sum_le_sum (fun j _=>by simpa using ds j)
  have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>Finset.sum_le_sum (s:=Finset.univ) (fun j _=>pt i j))
  simp only [←Finset.mul_sum,Finset.sum_add_distrib] at q
  unfold samplePower;rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [mean,q]) np.le

theorem integrated_samplePower {n p} [NeZero n] (P:RowLaw p) {M:ℝ} (mom:momentBound P 6 M):
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
    Integrable (fun x:Rows n p=>samplePower x 6) μ ∧ (∫x:Rows n p,samplePower x 6 ∂μ)≤p*M:=by
  intro μ
  have i0(i:Fin n)(j:Fin p):Integrable (fun x:Rows n p=>|x i j|^6) μ ∧ (∫x:Rows n p,|x i j|^6 ∂μ)≤M:=by
    have mp:=EmpiricalMoments.projection_preserves (P:Measure (Vec p)) i
    have im:Integrable (fun z:Vec p=>|z j|^6) (P:Measure (Vec p)):=by simpa only [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,rpow_natCast] using (mom j).1
    have m:Measurable (fun z:Vec p=>|z j|^6):=by fun_prop
    refine ⟨(mp.integrable_comp m.aestronglyMeasurable).2 im,?_⟩
    have eq:=integral_map (μ:=μ) (measurable_pi_apply i).aemeasurable (m.aestronglyMeasurable (μ:=μ.map (fun x=>x i)))
    rw [mp.map_eq] at eq
    apply eq.symm.trans_le
    simpa only [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,rpow_natCast] using (mom j).2
  have ii(i):=integrable_finset_sum Finset.univ (fun j _=>(i0 i j).1)
  refine ⟨(integrable_finset_sum _ (fun i _=>ii i)).div_const _,?_⟩
  unfold samplePower
  rw [integral_div,integral_finset_sum _ (fun i _=>ii i)]
  simp_rw [integral_finset_sum _ (fun j _=>(i0 _ j).1)]
  have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>Finset.sum_le_sum (s:=Finset.univ) (fun j _=>(i0 i j).2))
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos n)
  apply (div_le_iff₀ np).2
  apply q.trans_eq;dsimp;simp;ring

/-- Conditional empirical sixth-moment widths retain their n^-2 size after
integration under only sixth marginal moments. This is a moment estimate;
a boundary crossing still needs separate smoothing. -/
theorem integrated_sixth_width {n p} [NeZero n] (P:RowLaw p) {M:ℝ} (mom:momentBound P 6 M):
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
    (∫x:Rows n p,(1+samplePower (centered x) 6)/(n:ℝ)^2 ∂μ)≤(1+128*((p:ℝ)*M))/(n:ℝ)^2:=by
  intro μ
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  obtain ⟨i,bd⟩:=integrated_samplePower (n:=n) P mom
  have me:Measurable (fun x:Rows n p=>samplePower (centered x) 6):=by unfold samplePower centered;fun_prop
  have cn(x:Rows n p):0≤samplePower (centered x) 6:=by unfold samplePower;positivity
  have i2:Integrable (fun x:Rows n p=>samplePower (centered x) 6) μ:=(i.const_mul 128).mono' me.aestronglyMeasurable (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs,abs_of_nonneg (cn x)] using samplePower_center x))
  have s:=(integral_mono i2 (i.const_mul 128) samplePower_center)
  rw [integral_const_mul] at s
  rw [integral_div,integral_add (integrable_const _) i2,integral_const,measureReal_univ_eq_one,one_smul]
  change (∫x,samplePower x 6 ∂μ)≤_ at bd
  exact div_le_div_of_nonneg_right (by linarith only [s,bd]) (sq_nonneg _)
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.integrated_sixth_width
