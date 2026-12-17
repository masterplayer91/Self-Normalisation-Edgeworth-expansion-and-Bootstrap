import SelfNormalized.Section839IntPopTrim
import SelfNormalized.Section839IntPopComplete
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open EvenFit (outer)
open EvenFit.One (gramResponse)
open OrdinaryWildThreeHalves.AdaptiveSieve
set_option maxHeartbeats 3200000
variable {n p : ℕ} {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ K l g s β f η c τ B a : ℝ}

namespace Strip
open Base
variable {L r:ℝ} {Y:Vec p→ℝ}
variable [NeZero n] [NeZero p]

def restorePrice (M K η B L r:ℝ) := L/r^2+9*B^2*L+M/r^4*tailBudget M K η

/-- Restoring all discarded scores and coordinates costs order D³/n.
The retained inequalities here use the genuine self-normalized column. -/
theorem retained_restore (h:Response.Central P F M κ K η (Response.height η p) s)
    (mn:0≤M) (small:logSize n p^3/n≤1) (rp:0<r)
    (sc:HasScore (P:Measure (Vec p)) Y L) (ln:0≤L) (gb:|g| ≤ B*√(logSize n p)) :
    let μ:=Base.sample P n
    let X:=retained (n:=n) Y g r s
    let Z:=fun x:Rows n p=>maximum .upper x+g*empirical Y x
    |μ.real {x|Z x≤s}-μ.real {x|X x=∅}|≤restorePrice M K η B L r*(logSize n p^3/n):=by
  intro μ X Z
  let E:={x:Rows n p|∃i,r^2*(n:ℝ)^2/(logSize n p)^3 < Y (x i)^2}
  let T:={x:Rows n p|1/densityScale p < |g*empirical Y x|}
  let H:=large_entry n p r s
  let R:=logSize n p^3/n
  have eg:μ.real E ≤ L/r^2*R:=score_failure sc rp
  have tg:μ.real T ≤ 9*B^2*L*R:=mean_failure sc ln gb
  have hg:μ.real H ≤ M/r^4*tailBudget M K η*R:=entry_trim h mn small rp
  have sub:{x|Z x≤s} ⊆ {x|X x=∅}:=by
    intro x hx
    change X x = ∅
    apply Finset.ext
    intro j
    simp only [Finset.not_mem_empty,iff_false]
    intro hj
    have jt:component x j≤maximum .upper x:=Finset.le_sup' (f:=fun j=>coordScore .upper (component x j)) (mem_univ j)
    have q:s<component x j+g*empirical Y x := (mem_filter.mp hj).2.1
    exact (not_lt_of_ge ((add_le_add jt le_rfl).trans hx)) q
  have sup:{x|X x=∅} ⊆ {x|Z x≤s} ∪ ((E ∪ T) ∪ H):=by
    intro x hx
    by_cases z:Z x≤s
    · exact Or.inl z
    right
    by_cases he:x∈E
    · exact Or.inl (Or.inl he)
    by_cases ht:x∈T
    · exact Or.inl (Or.inr ht)
    right
    obtain ⟨j,_,eq⟩:=Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α:=Fin p))
      (fun j=>coordScore .upper (component x j))
    have eq':maximum .upper x=component x j:=eq
    have q:s<component x j+g*empirical Y x:=by rw [←eq'];exact lt_of_not_ge z
    have tr:g*empirical Y x ≤ margin p s := (le_abs_self _).trans
      ((le_of_not_gt ht).trans (le_add_of_nonneg_right (sqrt_nonneg _)))
    by_cases big : ∃i:Fin n,r*√n/√(logSize n p) < |x i j|
    · exact ⟨j,by linarith only [q,tr],big⟩
    exfalso
    have col (i:Fin n):|x i j|≤r*√n/√(logSize n p):=
      le_of_not_gt (fun v=>big ⟨i,v⟩)
    have sy (i:Fin n):Y (x i)^2≤r^2*(n:ℝ)^2/(logSize n p)^3:=
      le_of_not_gt (fun v=>he ⟨i,v⟩)
    have jj:j∈X x:=mem_filter.mpr ⟨mem_univ j,q,fun i=>⟨sy i,col i⟩⟩
    change X x=∅ at hx
    rw [hx] at jj
    exact Finset.not_mem_empty j jj
  have uu:μ.real ((E ∪ T) ∪ H)≤restorePrice M K η B L r*R := by
    apply (measureReal_union_le _ _).trans
    exact (add_le_add ((measureReal_union_le E T).trans (add_le_add eg tg)) hg).trans_eq
      (by unfold restorePrice; ring)
  have el:μ.real {x|X x=∅} ≤ μ.real {x|Z x≤s}+restorePrice M K η B L r*R :=
    (measureReal_mono sup).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl uu))
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (measureReal_mono sub))]
  exact sub_le_iff_le_add'.mpr el

#print axioms retained_restore
end Strip


namespace Response
variable [NeZero n] [NeZero p] {ν:ProbabilityMeasure ℝ} {z b r:ℝ}

def retainedEnergy (M κ K η c B:ℝ) :=
  (largeCost κ K η c*stretch κ K η c)^2 * Calibration.energy M (B^4)

def retainedCost (M κ K η c B z b r:ℝ) :=
  localCost M κ K η c B z b (Strip.restorePrice M K η 1 (retainedEnergy M κ K η c B) r)

/-- The population error at the actual level is reduced to only the local
signed approximation on *nonempty* retained intersections. The retained
statistic has the same self-normalization and common row score as the
population target. All discarded events have been charged. -/
theorem Calibrated.population_retained (w:Calibrated n P F M κ K η c a s f)
    (mn:0≤M) (wt:boundedWeights ν B)
    (l₀:0<stretch κ K η c ^ 2 * logSize 1 p)
    (size:mass (linearArray n P F s f⁻¹) ≤ √(stretch κ K η c ^ 2 * logSize 1 p))
    (small:logSize n p^3/n ≤ 1) (zn:0≤z) (bn:0≤b)
    (rp:0<r) :
    let D:=logSize n p
    let R:=D^3/n
    let m:=lastIndex (rate n p)
    let l:=stretch κ K η c ^ 2 * logSize 1 p
    let W:=fittedWeights n P F s f⁻¹ l l₀ size
    let g:=responseScale n P F s l*l/f
    let Y:=Strip.rowScore P W (fourth ν) (√(l/(n:ℝ)))
    let Z:=fun x:Rows n p=>maximum .upper x+g*empirical Y x
    let μ:=Base.sample P n
    let G:=movedCorrection n P F s g Y
    let e:=fun J=>b*R*cover (padded F s) z J
    let X:=Strip.retained (n:=n) (Strip.scaled n g Y) (√D) r s
    (∀J:Finset (Fin p), J.Nonempty → J.card≤m →
      |μ.real {x|J⊆X x} - (upperIntersection F J s + G J)| ≤ e J) →
    |μ.real {x|Z x≤s}-a| ≤ retainedCost M κ K η c B z b r*R := by
  intro D R m l W g Y Z μ G e X localEstimate
  obtain ⟨fp,_,_,_,_,_,_,_,_,_,_,gb⟩:=w.normalizations
  have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one n p)
  have rt:=zero_lt_one.trans_le (radius_one (η:=η) (U:=K) w.cen.kp w.cp.le)
  have sp:=responseScale_pos n P F s l
  have lp:0<l:=l₀
  have gn:0≤g:=by unfold g;positivity
  have cap:g≤largeCost κ K η c*stretch κ K η c*√D:=by
    refine le_trans gb ?_
    rw [sqrt_mul (sq_nonneg _),sqrt_sq rt.le,mul_assoc]
  have en:0≤Calibration.energy M (fourth ν):=by unfold Calibration.energy;positivity
  have eo:0≤retainedEnergy M κ K η c B:=by unfold retainedEnergy Calibration.energy;positivity
  have sc:HasScore (P:Measure (Vec p)) Y (Calibration.energy M (fourth ν)):=
    Strip.actual_score w.cen.law mn W (fourth ν) _
  let H:=Strip.scaled n g Y
  have hs:HasScore (P:Measure (Vec p)) H (retainedEnergy M κ K η c B):=by
    have hh:=sc.scale (g/√D)
    have gg: g/√D≤largeCost κ K η c*stretch κ K η c:=(div_le_iff₀ (sqrt_pos.mpr dp)).mpr cap
    have ub:=pow_le_pow_left₀ (div_nonneg gn (sqrt_nonneg _)) gg 2
    exact ⟨hh.meas,hh.int,hh.zero,hh.second,hh.est.trans
      (mul_le_mul ub (actual_energy_price mn wt) en (sq_nonneg _))⟩
  have xm:∀J,MeasurableSet (X ⁻¹' {J}):=Strip.retained_meas hs.meas _ _ _
  have shift (x:Rows n p):√D*empirical H x=g*empirical Y x:=by
    change √D*((∑i,H (x i))/n)=_
    rw [←mul_div_assoc]
    exact Strip.full_shift Y g x
  have same:(fun x:Rows n p=>maximum .upper x+√D*empirical H x)=Z:=
    funext fun x=>congrArg (maximum .upper x+·) (shift x)
  have rest := Strip.retained_restore w.cen mn small rp hs eo
    (show |√D|≤1*√D by rw [abs_of_nonneg (sqrt_nonneg _),one_mul])
  change |μ.real {x| (fun u:Rows n p=>maximum .upper u+√D*empirical H u) x≤s}-
    μ.real {x|X x=∅}| ≤ Strip.restorePrice M K η 1 (retainedEnergy M κ K η c B) r*R at rest
  rw [same] at rest
  exact w.population_local mn wt l₀ size small zn bn X xm rest localEstimate

#print axioms Calibrated.population_retained
end Response
end OrdinaryWildThreeHalves.Calibration.Endpoints
