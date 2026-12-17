import FaceDeletion
open MeasureTheory Set Real
open scoped ENNReal BigOperators
noncomputable section
namespace SelfNormalized.FaceDeletion
open SelfNormalized.Deletion SelfNormalized.EndpointVariance

def upper (μ:Measure ℝ) (m:ℕ) (f:ℝ→ℝ) (t:ℝ) := (iid μ m).real {x | t≤root (fun i=>f (x i))}

/-- A marked weak excursion can be charged to one row and a weak excursion in m remaining
rows. The reduced threshold squares to t²−2; this version is uniform over atomic laws. -/
theorem one_row_upper (μ:Measure ℝ) [IsProbabilityMeasure μ] (m:ℕ) (τ:ℝ) {t:ℝ} (ht:2≤t) :
    upper μ (m+1) id t ≤ upper μ (m+1) (truncate τ) t+
      (m+1:ℕ)*μ.real (marks τ)*upper μ m id (sqrt (t^2-2)) := by
  classical
  let b := sqrt (t^2-1)
  have sp : 0≤t^2-1 := by nlinarith
  have bp : 1<b := by dsimp [b];exact (lt_sqrt (by norm_num)).mpr (by nlinarith)
  have bt : b<t := by dsimp [b];exact (sqrt_lt' (by linarith)).mpr (by linarith)
  have eq : sqrt (b^2-1)=sqrt (t^2-2) := by dsimp [b];rw [sq_sqrt sp];congr 1;ring
  let Z := {x:Fin (m+1)→ℝ | (∃i,x i∈marks τ) ∧ b<root x}
  have sub : {x : Fin (m+1)→ℝ | t≤root x} ⊆ {x | t≤root (fun i=>truncate τ (x i))}∪Z := by
    intro x he;by_cases mark : ∃i,x i∈marks τ
    · exact Or.inr ⟨mark,bt.trans_le he⟩
    · left;have e : (fun i=>truncate τ (x i))=x := by funext i;exact if_pos (le_of_not_gt (fun h=>mark ⟨i,h⟩))
      change t≤root (fun i=>truncate τ (x i));rwa [e]
  have H := marked_tail (n:=m) μ (marks τ) (measurableSet_lt measurable_const measurable_id.abs) bp
  rw [eq] at H
  have h' := ENNReal.toReal_mono (by finiteness) H
  have h2 : (iid μ (m+1)).real Z ≤ ((m+1:ℕ):ℝ)*μ.real (marks τ)*(iid μ m).real {x|sqrt (t^2-2)<root x} := by
    simpa only [measureReal_def,Z,ENNReal.toReal_mul,ENNReal.toReal_natCast] using h'
  have h3 : (iid μ m).real {x|sqrt (t^2-2)<root x}≤upper μ m id (sqrt (t^2-2)) := by
    apply measureReal_mono
    · intro y hy;change _<root y at hy;exact hy.le
    · finiteness
  exact (measureReal_mono sub).trans ((measureReal_union_le ..).trans (add_le_add_left (h2.trans
    (mul_le_mul_of_nonneg_left h3 (by positivity))) _))

/-- Uniformly restore the original scalar moderate-deviation upper bound from the clipped
upper bound. Induction preserves m−t²/2, permitting the clipped estimate only for the large
sample sizes actually visited. The sole smallness budget is N times the marginal mark probability. -/
theorem restore_uniform (μ:Measure ℝ) [IsProbabilityMeasure μ] (τ:ℝ) (N:ℕ) {F H K B:ℝ}
    (fp : 0≤F) (bp : 0≤B) (big : centralFactor≤B) (base : 2*K≤B)
    (mark : (N:ℝ)*μ.real (marks τ)*(2*exp 1)≤1/2)
    (cut : ∀ m≤N,∀ t:ℝ, 2≤t → t≤H → F+t^2/2≤m → upper μ m (truncate τ) t≤K*gaussianTail t) :
    ∀ m≤N,∀ t:ℝ,0≤t → t≤H → F+t^2/2≤m → upper μ m id t≤B*gaussianTail t := by
  have central' (m:ℕ) {t:ℝ} (hp:0≤t) (ht:t≤2) : upper μ m id t≤B*gaussianTail t := by
    have gs : 0≤gaussianTail t := ENNReal.toReal_nonneg
    have z:=gaussian_mass_budget (t:=t) (k:=2) (by nlinarith)
    norm_num only [show (2:ℝ)*2=4 by norm_num] at z
    have c : 0<(sqrt (2*π))⁻¹*exp (-1) := by positivity
    have base1 : 1≤centralFactor*gaussianTail t := by unfold centralFactor;rw [div_mul_eq_mul_div,le_div_iff₀ c];linarith
    exact (measureReal_le_one (μ:=iid μ m)).trans (base1.trans (mul_le_mul_of_nonneg_right big gs))
  intro m
  induction m with
  | zero =>
    intro _ t hp _ t2
    exact central' 0 hp (by norm_num at t2;nlinarith)
  | succ m ih =>
    intro hm t hp hH t2
    by_cases ht : 2≤t
    · let u:=sqrt (t^2-2)
      have u2 : u^2=t^2-2 := sq_sqrt (by nlinarith)
      have ut : u≤t := by dsimp [u];apply (sqrt_le_iff).mpr;exact ⟨hp,by linarith⟩
      have us : F+u^2/2≤m := by rw [u2];push_cast at t2;linarith
      have prev := ih (Nat.le_of_succ_le hm) u (sqrt_nonneg _) (ut.trans hH) us
      have gt := gaussian_tail_after_deletion (t:=t) (k:=2) hp (by nlinarith)
      norm_num only [show (2:ℝ)/2=1 by norm_num] at gt
      have fg : 0≤gaussianTail t := ENNReal.toReal_nonneg
      have pmark : 0≤μ.real (marks τ) := ENNReal.toReal_nonneg
      have S : ((m+1:ℕ):ℝ)*μ.real (marks τ)*(2*exp 1)≤1/2 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) pmark) (by positivity)).trans mark
      have exp_bound := prev.trans (mul_le_mul_of_nonneg_left gt bp)
      have cmp := mul_le_mul_of_nonneg_left exp_bound (show 0≤((m+1:ℕ):ℝ)*μ.real (marks τ) by positivity)
      have bnd := add_le_add (cut (m+1) hm t ht hH t2) cmp
      apply (one_row_upper μ m τ ht).trans (bnd.trans ?_)
      have G := mul_le_mul_of_nonneg_right S (mul_nonneg bp fg)
      nlinarith [mul_le_mul_of_nonneg_right base fg]
    · exact central' _ hp (le_of_not_ge ht)

end SelfNormalized.FaceDeletion
end
