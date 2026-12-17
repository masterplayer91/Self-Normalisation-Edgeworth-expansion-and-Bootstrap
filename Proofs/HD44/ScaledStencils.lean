import HD44.PairedScatter
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq likelihood translated_mass)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Steps
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {x : E}
lemma mixed_limit_any {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ k, 0 < s k) (hf : ContDiffAt ℝ ∞ f x) (v w : E) :
    Tendsto (fun k => delta33 (fun s t => f (x + s • v + t • w)) (s k)) atTop
      (𝓝 (jet (pair3 v w) f x / 144)) := by
  have t : Tendsto (fun k => -(2*s k)) atTop (𝓝 0) := by
    simpa using (hs.const_mul 2).neg
  have e : Tendsto (fun k => x + (-(2*s k)) • w + (-(2*s k)) • v) atTop (𝓝 x) := by
    simpa using ((tendsto_const_nhds (x := x)).add (t.smul_const w)).add (t.smul_const v)
  simp_rw [← mixed]
  exact (general_limit hf _ e hs hp).div_const _

lemma four_limit_any {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ k, 0 < s k) (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    Tendsto (fun k => delta4 (fun s => f (x + s • v)) (s k)) atTop
      (𝓝 (jet [v,v,v,v] f x / 24)) := by
  have t : Tendsto (fun k => -(2*s k)) atTop (𝓝 0) := by
    simpa using (hs.const_mul 2).neg
  have e : Tendsto (fun k => x + (-(2*s k)) • v) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (t.smul_const v)
  simp_rw [← four]
  exact (general_limit hf _ e hs hp).div_const _


end Steps

namespace Tilt
open OrdinaryWildThreeHalves.Calibration.Endpoints
open Steps
variable {n m p : ℕ} [NeZero p] [NeZero m] [NeZero n] {q η T α : ℝ}
variable {D : Rows m p} {I : Finset (Fin p)}

lemma probe_scale (n : ℕ) [NeZero n] (q α : ℝ) (D : Rows m p) (x y : Vec p)
    (c s t : ℝ) (I : Finset (Fin p)) :
    probe n q α D (c • x) (c • y) s t I = probe n q α D x y (c*s) (c*t) I := by
  have e : extendRows D (c • x) (c • y) s t = extendRows D x y (c*s) (c*t) := by
    simp only [extendRows,smul_smul,mul_comm c]
  simp only [probe,e,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm c]

lemma fourth_scale (f : ℝ → ℝ) {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    delta4 (fun t => f (c*t)) s = c^4 * delta4 f (c*s) := by
  simp only [delta4,mul_neg,mul_zero,show c*(2*s)=2*(c*s) by ring]
  field_simp
  ring

lemma third_scale (f : ℝ → ℝ → ℝ) {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    delta33 (fun u v => f (c*u) (c*v)) s = c^6 * delta33 f (c*s) := by
  simp only [delta33,delta3,mul_neg,show c*(2*s)=2*(c*s) by ring]
  field_simp
  ring

namespace Central
variable (h : Central n D q η T α)
include h
theorem fourth_any {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ k, 0 < r k) (x : Vec p) (hi : I.card ≤ order n p) :
    Tendsto (fun k => delta4 (fun s => probe n q α D x 0 s 0 I) (r k)) atTop
      (𝓝 (d4 n q α D x I)) := by
  have e := four_limit_any hr hp (h.smooth_probe hi (x,0)) (v₁ p)
  unfold d4
  have eq (s : ℝ) : (((x,(0:Vec p)),(0:ℝ),(0:ℝ)) + s • v₁ p) = ((x,0),s,0) := by
    ext <;> simp [v₁]
  simp only [eq] at e
  exact e

theorem paired_any {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ k, 0 < r k) (x y : Vec p) (hi : I.card ≤ order n p) :
    Tendsto (fun k => delta33 (fun s t => probe n q α D x y s t I) (r k)) atTop
      (𝓝 (d33 n q α D x y I)) := by
  have e := mixed_limit_any hr hp (h.smooth_probe hi (x,y)) (v₁ p) (v₂ p)
  have eq (s t : ℝ) : (((x,y),(0:ℝ),(0:ℝ)) + s • v₁ p + t • v₂ p) = ((x,y),s,t) := by
    ext <;> simp [v₁,v₂]
  simp only [eq] at e
  exact e


theorem scale_fourth (x : Vec p) (hi : I.card ≤ order n p) {c : ℝ} (hc : 0 < c) :
    d4 n q α D (c • x) I = c^4 * d4 n q α D x I := by
  have t : Tendsto (fun k => c*mesh k) atTop (𝓝 0) := by simpa using mesh_zero.const_mul c
  have e := h.fourth_any t (fun k => mul_pos hc (mesh_pos k)) x hi
  apply tendsto_nhds_unique (h.fourth_tendsto (c • x) hi)
  refine (e.const_mul (c^4)).congr fun k => ?_
  have eq (s) : probe n q α D (c • x) 0 s 0 I = probe n q α D x 0 (c*s) 0 I := by
    simpa only [smul_zero,mul_zero] using probe_scale n q α D x 0 c s 0 I
  simp only [eq]
  exact (fourth_scale (fun u => probe n q α D x 0 u 0 I) hc (mesh_pos k)).symm

theorem scale_paired (x y : Vec p) (hi : I.card ≤ order n p) {c : ℝ} (hc : 0 < c) :
    d33 n q α D (c • x) (c • y) I = c^6 * d33 n q α D x y I := by
  have t : Tendsto (fun k => c*mesh k) atTop (𝓝 0) := by simpa using mesh_zero.const_mul c
  have e := h.paired_any t (fun k => mul_pos hc (mesh_pos k)) x y hi
  apply tendsto_nhds_unique (h.paired_tendsto (c • x) (c • y) hi)
  refine (e.const_mul (c^6)).congr fun k => ?_
  simp only [probe_scale]
  exact (third_scale (fun u v => probe n q α D x y u v I) hc (mesh_pos k)).symm

end Central

end Tilt

end HD44.Six.Counts.SparseRank
