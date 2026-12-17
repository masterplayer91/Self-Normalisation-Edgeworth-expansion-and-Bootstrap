import HD44.WZSmall
import HD44.WZFinite
open Real MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
namespace Envelope
variable {E ι : Type} {r : E → ℝ} {f g : ℝ → E → ℂ} {ε C : ℝ}


def Tame (r : E → ℝ) (f : ℝ → E → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ g, Sep r g ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ y, ‖f h y - g h y‖ ≤ C * exp (ε * r y ^ 2)

theorem Small.bound (hf : Small r f) (ep : 0 < ε) :
    ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ y, ‖f h y‖ ≤ ε * r y ^ 2 := by
  obtain ⟨C,_,bd⟩ := hf.2
  have lt : ∀ᶠ h in 𝓝[≠] (0:ℝ), C * |h| < ε := by
    have l : Tendsto (fun h : ℝ => C * |h|) (𝓝[≠] 0) (𝓝 (C * |(0:ℝ)|)) :=
      (continuous_const.mul continuous_id.abs).continuousWithinAt
    exact l.eventually (gt_mem_nhds (by simpa using ep))
  filter_upwards [bd,lt] with h a b
  exact fun y => (a y).trans (mul_le_mul_of_nonneg_right b.le (sq_nonneg _))

theorem Small.exponential (hf : Small r f) (ep : 0 < ε) :
    ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ y, ‖Complex.exp (f h y)‖ ≤ 1 * exp (ε * r y ^ 2) := by
  filter_upwards [hf.bound ep] with h a
  intro y
  rw [one_mul,Complex.norm_exp,exp_le_exp]
  exact (Complex.re_le_norm _).trans (a y)

theorem Tame.add (hf : Tame r f) (hg : Tame r g) : Tame r (fun h y => f h y + g h y) := by
  intro ε e
  obtain ⟨F,hF,C,cn,bf⟩ := hf ε e
  obtain ⟨G,hG,D,dn,bg⟩ := hg ε e
  refine ⟨_,hF.add hG,C+D,add_nonneg cn dn,?_⟩
  filter_upwards [bf,bg] with h a b
  intro y
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le ..).trans (add_le_add (a y) (b y))

theorem Tame.scale (hf : Tame r f) (c : ℂ) : Tame r (fun h y => c * f h y) := by
  intro ε e
  obtain ⟨F,hF,C,cn,bf⟩ := hf ε e
  refine ⟨_,(Sep.time r (fun _ => c)).mul hF,‖c‖*C,by positivity,?_⟩
  filter_upwards [bf] with h a
  intro y
  rw [←mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (a y) (norm_nonneg _)

theorem Tame.congr (hf : Tame r f) (eq : ∀ h y, f h y = g h y) : Tame r g :=
  (show f = g by funext h y; exact eq h y) ▸ hf

theorem Tame.major {l : E → ℂ} (hf : Tame r f)
    (pt : ∀ y, Tendsto (fun h => f h y) (𝓝[≠] (0:ℝ)) (𝓝 (l y))) (ep : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ y, ‖f h y‖ ≤ C * exp (ε * r y ^ 2) := by
  obtain ⟨F,⟨ι,_,a,b,bs,eq⟩,C,cn,bf⟩ := hf ε ep
  let w := fun y => exp (ε * r y ^ 2)
  have ptF : ∀ y, ∃ A : ℝ, ∀ᶠ h in 𝓝[≠] (0:ℝ), ‖∑ i, a h i * b i y‖ ≤ A := by
    intro y
    refine ⟨(‖l y‖+1) + C*w y,?_⟩
    filter_upwards [bf, (pt y).norm.eventually (gt_mem_nhds (lt_add_one _))] with h bd ph
    rw [←eq]
    have bdy := bd y
    rw [norm_sub_rev] at bdy
    exact (norm_le_norm_add_norm_sub' _ (f h y)).trans (add_le_add ph.le bdy)
  obtain ⟨A,an,bd⟩ := uniform_finite E ι w (fun _ => exp_pos _) a b (fun i => bs i ε ep) ptF
  refine ⟨A+C,add_nonneg an cn,?_⟩
  filter_upwards [bf,bd] with h b₁ b₂
  intro y
  rw [add_mul]
  have hb := b₂ y
  rw [←eq] at hb
  exact (norm_le_norm_add_norm_sub' _ (F h y)).trans (add_le_add hb (b₁ y))

end Envelope
end HD44.Six.Counts.SparseRank.Tiles
