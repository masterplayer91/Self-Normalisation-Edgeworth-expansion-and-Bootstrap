import SelfNormalized.Section816Signed
import SelfNormalized.Section814W4Sum
import Theorem43SingleObserved

open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Section811
variable {n p : ℕ}
set_option maxHeartbeats 1500000

theorem signedStrip_zero {ν:ProbabilityMeasure ℝ} (ac:(ν:Measure ℝ) ≪ volume)
    (y:Rows n p) (j:Fin p) (hd:0<∑i,dev y i j ^ 2) :
    (sample ν n).real (signedStripSet y 0 j) = 0 := by
  have e:∃i, dev y i j≠0:= by
    by_contra! h
    simp [h] at hd
  obtain ⟨i,hi⟩:=e
  have a : ∀ᵐ w ∂sample ν n, |column (resample y w) j|≠0 :=
    SelfNormalized.WildCube.Observed.Calibration.column_atom ac y j i hi 0
  rw [Measure.real, ENNReal.toReal_eq_zero_iff]
  left
  suffices hn : ∀ᵐ w ∂sample ν n, w ∉ signedStripSet y 0 j by simpa using ae_iff.mp hn
  filter_upwards [a] with w hw
  intro mem
  simp only [signedStripSet,Set.mem_setOf_eq,abs_zero,zero_mul,sub_zero,zero_div,abs_nonpos_iff] at mem
  apply hw
  rw [column_resample_eq]
  have z : 0 < (n:ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have v : 0 < natScale y j := Real.sqrt_pos.mpr (div_pos hd z)
  have pn := mul_pos (Real.sqrt_pos.mpr z) v
  have nz : numer y w j = 0 := (div_eq_zero_iff.mp mem).resolve_right pn.ne'
  simp [nz]

theorem signedStrip_reflect (y:Rows n p) (j:Fin p) (s:ℝ) (sn:s<0) :
    signedStripSet y s j = stripSet (-y) (-s) j := by
  have devneg (i:Fin n) : dev (-y) i j= -dev y i j := by
    simp only [dev,Pi.neg_apply,sum_neg_distrib,neg_div]
    ring
  have scale : natScale (-y) j = natScale y j := by simp only [natScale,devneg,neg_sq]
  have nl (w) : linStat (-y) (natScale (-y)) w j = -linStat y (natScale y) w j := by
    simp only [linStat,numer,scale,devneg,mul_neg,sum_neg_distrib,neg_div]
  have nq (w) : quadDev (-y) (natScale (-y)) w j=quadDev y (natScale y) w j := by
    simp only [quadDev,quadr,scale,devneg,neg_sq]
  ext w
  simp only [signedStripSet,stripSet,Set.mem_setOf_eq,nl,nq,abs_of_neg sn]
  simp only [neg_mul,neg_sub_neg,abs_sub_comm (s * _)]

theorem signedStripMax_W4 {p : ℕ} (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) (y : Rows n p) (s : ℝ) (S : Finset (Fin p)) (hn : 0 < n)
    (hD : ∀ j ∈ S, 0 < ∑ i, dev y i j ^ 2) {c u₁ T₀ : ℝ} (M m₄ Ξ : Fin p → ℝ)
    (ac:(ν:Measure ℝ) ≪ volume) (hc : 0 < c) (hu₁ : 0 < u₁) (hΞ : ∀ j ∈ S, 0 ≤ Ξ j)
    (hm₄ : ∀ j ∈ S, 0 < m₄ j) (hM : ∀ j ∈ S, 0 < M j)
    (hMa : ∀ j ∈ S, ∀ i, colA y j i ^ 2 ≤ M j) (hM4 : ∀ j ∈ S, M j ≤ 1 / 4)
    (h4 : ∀ j ∈ S, ∑ i, colA y j i ^ 4 ≤ m₄ j)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθ : ∀ j ∈ S, ∀ i, |s * colA y j i| ≤ T₀) (ha : ∀ j ∈ S, ∀ i, Ξ j ^ 2 * colA y j i ^ 2 ≤ u₁ ^ 2)
    (hτB : ∀ j ∈ S, ∀ i, |s * colA y j i| * B ≤ 1)
    (hsM : ∀ j ∈ S, 2 * s ^ 2 * M j * (B ^ 2 + 1) ≤ 1 / 2) :
    signedStripMax ν y s S ≤ ∑ j ∈ S, w4Col B |s| c (M j) (m₄ j) (Ξ j) := by

  rcases lt_trichotomy 0 s with pos|zero|neg
  · have id:signedStripMax ν y s S = stripMax ν y s S := by
      simp only [signedStripMax,stripMax,signedStripSet,stripSet,abs_of_pos pos]
    rw [id,abs_of_pos pos]
    exact stripMax_W4 ν weights hB y s S hn hD M m₄ Ξ pos hc hu₁ hΞ hm₄ hM hMa hM4 h4 hdampT hθ ha hτB hsM
  · subst s
    apply sum_le_sum
    intro j hj
    rw [signedStrip_zero ac y j (hD j hj)]
    unfold w4Col
    simp only [abs_zero,zero_mul,zero_div,mul_zero,zero_add,add_zero]
    positivity
  · have id:signedStripMax ν y s S = stripMax ν (-y) (-s) S :=
      sum_congr rfl fun j _=>by rw [signedStrip_reflect y j s neg]
    have dn (j:Fin p) (i:Fin n):dev (-y) i j= -dev y i j := by
      simp only [dev,Pi.neg_apply,sum_neg_distrib,neg_div]
      ring
    have cn (j:Fin p) (i:Fin n):colA (-y) j i= -colA y j i:=by
      simp only [colA,dn,neg_sq,neg_div]
    rw [id,abs_of_neg neg]
    refine stripMax_W4 ν weights hB (-y) (-s) S hn ?_ M m₄ Ξ (neg_pos.mpr neg) hc hu₁ hΞ hm₄ hM ?_ hM4 ?_ hdampT ?_ ?_ ?_ ?_
    · simpa only [dn,neg_sq] using hD
    · simpa only [cn,neg_sq] using hMa
    · simpa only [cn,Even.neg_pow (by decide : Even 4)] using h4
    · simpa only [cn,neg_mul_neg] using hθ
    · simpa only [cn,neg_sq] using ha
    · simpa only [cn,neg_mul_neg] using hτB
    · simpa only [neg_sq] using hsM
end OrdinaryWildThreeHalves.Section811
