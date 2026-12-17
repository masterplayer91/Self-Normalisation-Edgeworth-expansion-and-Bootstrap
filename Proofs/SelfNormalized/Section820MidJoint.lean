import SelfNormalized.Section820MidMove
import SelfNormalized.Section820MidLoose
import SelfNormalized.Section811Strip

/-! Probability bound for all middle diagnostics of the actual refit.
The auxiliary raw product has iid rows, so concentration is used before
the deterministic comparison for the common mask. -/
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

variable {n p:ℕ} {M κ K c b b₀ B Q H D:ℝ} {ν:ProbabilityMeasure ℝ} {P:ProbabilityMeasure (Vec p)}

variable {V R:ℝ}

theorem both_good_transfer [NeZero n] [NeZero p] (wt:weightClass ν B)
    (data:dataClass P M κ K) (bp:0<b) (bu:b≤1) (bp₀:0<b₀)
    (gap:b₀*(B+1)≤b/4) (ru:rate n p≤1)
    (vn:0≤V) (qn:0≤Q) (x:Rows n p) (w:Vec n) (bd:∀i,|w i|≤B)
    (orig:GoodMid P b₀ V x)
    (direct:LooseGoodMid (jointRaw P ν) b (B^2+2) Q (pairRows x w)) :
    BothGoodMid P b₀ b (movedConstant (B*V) Q) x (resample x w) := by
  let D:=logSize n p
  let m:ℝ:=truncOrder (rate n p)
  let a:=m*D
  let S:=b*√n/(m*√D)
  let h:=b₀*√n/(m*√D)
  let d:=B*V*(√D/√n)
  let z:=pairRows x w
  let y:=resample x w
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have bn:0≤B:=(abs_nonneg _).trans (bd 0)
  obtain ⟨_,mm,_,sp,ss,ss₃⟩:=both_scale (n:=n) (p:=p) bp bu bp₀ bn gap ru
  obtain ⟨a1,c₂,c₃,c₁⟩:=move_scale (n:=n) (p:=p) bp bu (mul_nonneg bn vn) qn ru
  have zz(i j): |z i j| ≤ B*|x i j| := by
    rw [show z i j=w i*x i j by rfl,abs_mul]
    exact mul_le_mul_of_nonneg_right (bd i) (abs_nonneg _)
  have good(j) (ok:x∉omittedColumn b₀ j):z∉looseOmitted b (B^2+2) j :=
    raw_retained bp bu bp₀ bn gap ru x z zz j ok
  have small(j i) (l:|x i j|≤h):|z i j|≤S/2 :=
    (zz i j).trans ((mul_le_mul_of_nonneg_left l bn).trans mm)
  have move(j) (ok:x∉omittedColumn b₀ j) (i):|y i j-z i j|≤d:=by
    rw [show y i j-z i j = -(w i*((∑r,x r j)/(n:ℝ))) by unfold y z pairRows resample; ring,
      abs_neg,abs_mul]
    exact (mul_le_mul (bd i) (orig.2.2 j ok) (abs_nonneg _) bn).trans_eq
      (by unfold d D;ring)
  have count(j) (ok:x∉omittedColumn b₀ j):(∑i,hit h (x i j))≤2 :=
    le_of_not_gt fun e=>ok (Or.inr (Or.inl e.le))
  have gram(j l) (oj:x∉omittedColumn b₀ j) (ol:x∉omittedColumn b₀ l):
      |(∑i,cut S (z i j)/√n*(cut S (z i l)/√n))-
        ∫v,v j*v l ∂(P:Measure (Vec p))|≤Q/a := by
    rw [←jointRaw_cov wt data]
    exact direct.1 j l (good j oj) (good l ol)
  have norm(j) (ok:x∉omittedColumn b₀ j): (∑i,(cut S (z i j))^2) ≤ n*(1+Q) := by
    have g:=(abs_le.mp (gram j j ok ok)).2
    simp only [div_mul_div_comm,←sq,div_pow,sq_sqrt np.le,←sum_div,(data.1 j).2.1] at g
    rw [mul_comm,←div_le_iff₀ np]
    linarith only [g,div_le_self qn (show 1≤a from a1)]
  refine ⟨?_,?_,?_⟩
  · intro j l oj _ ol _
    have p:=shift_pair (x:=fun i=>x i j) (y:=fun i=>x i l)
      (a:=fun i=>y i j) (b:=fun i=>y i l) (u:=fun i=>z i j) (v:=fun i=>z i l)
      (S:=S) sp.le (move j oj) (move l ol) (small j) (small l) (count j oj) (count l ol)
      (norm j oj) (norm l ol)
    refine (abs_sub_le _ _ _).trans ((add_le_add p (gram j l oj ol)).trans ?_)
    exact (add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left ss (by norm_num:(0:ℝ)≤8)) _) _).trans c₂
  · intro j oj _
    have p:=shift_cube (x:=fun i=>x i j) (a:=fun i=>y i j) (u:=fun i=>z i j)
      (S:=S) sp.le (move j oj) (small j) (count j oj)
    exact p.trans ((add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add_right (direct.2.1 j (good j oj)) _) (by norm_num:(0:ℝ)≤4))
      (mul_le_mul_of_nonneg_left ss₃ (by norm_num:(0:ℝ)≤2))).trans c₃)
  · intro j oj _
    exact (move_mean (fun i=>z i j) (fun i=>y i j) (move j oj)).trans
      ((add_le_add_right (direct.2.2 j (good j oj)) _).trans c₁)

/-- Joint probability bound on the common retained mask. -/
theorem both_good_mid (wt:weightClass ν B) (mn:0≤M) (bp:0<b) (bu:b≤1) (bp₀:0<b₀)
    (gap:b₀*(B+1)≤b/4):
    ∃ Q:ℝ, 0<Q ∧ ∀(n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)),
    dataClass P M κ K → rate n p≤1 →
    ((sample P n).prod (sample ν n)).real
      {z|¬BothGoodMid P b₀ b Q z.1 (resample z.1 z.2)} ≤ 12 * rate n p^2 := by
  obtain ⟨v,hv⟩:=wt.2.2.exists
  have bn:0≤B:=(abs_nonneg v).trans hv
  have cu:b₀≤1:=by linarith only [mul_nonneg bp₀.le bn,gap,bu]
  obtain ⟨V,vp,e₁⟩:=good_mid (κ:=κ) (K:=K) mn bp₀ cu
  obtain ⟨Q,qp,e₂⟩:=loose_good_mid (κ:=κ) (K:=K)
    (show 0≤B^2+2 by positivity) (show 0≤B^4*M by positivity) bp bu
  refine ⟨_,moved_pos (mul_nonneg bn vp.le) qp,?_⟩
  intro n p _ _ P data ru
  let μ:=(sample P n).prod (sample ν n)
  let E:={x:Rows n p|¬GoodMid P b₀ V x}
  let F:={z:Rows n p|¬LooseGoodMid (jointRaw P ν) b (B^2+2) Q z}
  let A:Set (Rows n p × Vec n):=Prod.fst ⁻¹' E
  let C:=(fun z:Rows n p × Vec n=>pairRows z.1 z.2) ⁻¹' F
  have first:MeasurePreserving Prod.fst μ (sample P n):=⟨measurable_fst,by simp [μ]⟩
  have u:μ.real A≤6*rate n p^2 :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (first.measure_preimage_le E)).trans (e₁ n p P data ru)
  have v:μ.real C≤6*rate n p^2 :=
    (ENNReal.toReal_mono (measure_ne_top _ _) ((jointRaw_mp P ν n).measure_preimage_le F)).trans
      (e₂ n p _ (jointRaw_data wt data) ru)
  have wb:∀ᵐ w ∂ sample ν n, ∀i,|w i|≤B:=ae_all_iff.mpr fun i=>Section811.coord_ae wt.2.2 i
  refine le_trans (b:=μ.real (A ∪ C)) ?_ (((measureReal_union_le ..).trans (add_le_add u v)).trans_eq (by ring))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae wb] with z wz
  intro hz
  by_contra out
  have a:GoodMid P b₀ V z.1:=by
    by_contra h;exact out (Or.inl h)
  have r:LooseGoodMid (jointRaw P ν) b (B^2+2) Q (pairRows z.1 z.2):=by
    by_contra h;exact out (Or.inr h)
  exact hz (both_good_transfer wt data bp bu bp₀ gap ru vp.le qp.le z.1 z.2 wz a r)

end OrdinaryWildThreeHalves.EvenFit.One
end
