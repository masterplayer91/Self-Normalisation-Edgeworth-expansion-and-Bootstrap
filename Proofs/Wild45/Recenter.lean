import Wild45.Chance
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

open Finset
namespace Design
theorem good {X : Type*} {l : Filter X} (y : X → Design)
    (a : Tendsto (fun x => (y x).marked) l (𝓝 u))
    (v : Tendsto (fun x => (y x).var) l (𝓝 1))
    (i : Tendsto (fun x => (y x).inv) l (𝓝 0))
    (f : Tendsto (fun x => (y x).four) l (𝓝 0))
    (d : Tendsto (fun x => (y x).drift) l (𝓝 0)) :
    Tendsto y l (near u) := by
  apply tendsto_comap_iff.mpr
  have h := (((i.add (a.sub_const u).abs).add (v.sub_const 1).abs).add f).add d
  simpa only [sub_self,abs_zero,add_zero,defect,Function.comp_def] using h

def center (p : Design) : Design := ⟨p.n,p.i,centered p.X⟩
def mean (p : Design) := p.total * p.inv
theorem center_z (p : Design) (i : Fin p.n) :
    p.center.z i = p.z i - p.mean := by
  simp only [center,z,centered,mean,total,inv,←sum_div]
  ring

theorem center_total (p : Design) : p.center.total = 0 := by
  have np := p.np
  change (∑ i:Fin p.n,p.center.z i) = _
  simp_rw [center_z]
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change p.total - _ = _
  unfold mean inv
  field_simp

theorem mean_sq (p : Design) : p.mean^2 = p.drift*p.inv := by
  unfold mean drift;ring

theorem center_variance (p : Design) :
    p.center.var = p.marked^2 + p.var - p.drift - (p.marked - p.mean)^2 := by
  have e : p.center.marked = p.marked-p.mean := center_z p p.i
  have q := p.center.full
  change (∑ j : Fin p.n,p.center.z j ^ 2) = _ at q
  simp_rw [center_z,sub_sq] at q
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,←mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,p.full,e] at q
  change p.marked^2 + p.var - 2*p.total*p.mean + p.n*p.mean^2 = _ at q
  have k : (p.n:ℝ)*p.mean^2 = p.drift := by
    rw [p.mean_sq,mul_left_comm,inv,mul_inv_cancel₀ p.np.ne',mul_one]
  have j : 2*p.total*p.mean = 2*p.drift := by unfold mean drift;ring
  linarith

theorem center_four (p : Design) :
    p.center.four ≤ 8*p.four + 8*p.drift^2*p.inv := by
  have h (j : Fin p.n) :
      p.center.coef j ^ 4 ≤ 8*p.coef j ^ 4 + 8*p.mean^4 := by
    by_cases e : j = p.i
    · subst j; simp only [coef,show p.center.i = p.i from rfl,if_true];nlinarith [sq_nonneg (p.mean^2)]
    · simp only [coef,show p.center.i = p.i from rfl,e,if_false,center_z]
      have a := sq_nonneg ((p.z j)^2-p.mean^2)
      have b := sq_nonneg (p.z j+p.mean)
      have c : (p.z j-p.mean)^2 ≤ 2*((p.z j)^2+p.mean^2) := by nlinarith
      nlinarith [pow_le_pow_left₀ (sq_nonneg _) c 2]
  change (∑ j : Fin p.n,p.center.coef j^4) ≤ _
  apply (sum_le_sum (s:=univ) fun i _ => h i).trans
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    show p.mean^4 = (p.mean^2)^2 by ring,mean_sq]
  unfold four
  have k : (p.n:ℝ) * p.inv = 1 := mul_inv_cancel₀ p.np.ne'
  exact le_of_eq (by linear_combination 8*p.drift^2*p.inv*k)

theorem recentered (u : ℝ) : Tendsto center (near u) (near u) := by
  have me : Tendsto mean (near u) (𝓝 0) := by
    apply sq_to_zero
    simp_rw [mean_sq]
    simpa using (lim_drift u).mul (lim_inv u)
  apply good
  · have eq (p : Design) : p.center.marked = p.marked - p.mean := center_z p p.i
    simp_rw [eq];simpa using (lim_mark u).sub me
  · simp_rw [center_variance]
    have h := ((((lim_mark u).pow 2).add (lim_var u)).sub (lim_drift u)).sub
      (((lim_mark u).sub me).pow 2)
    simpa using h
  · exact lim_inv u
  · have q := ((lim_four u).const_mul 8).add
      ((((lim_drift u).pow 2).const_mul 8).mul (lim_inv u))
    norm_num at q
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds q
      (fun p => p.center.fp) center_four
  · simp [drift,center_total,tendsto_const_nhds]
end Design

end Wild45
