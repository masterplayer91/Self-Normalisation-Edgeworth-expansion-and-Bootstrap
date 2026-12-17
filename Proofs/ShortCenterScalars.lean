import MixBoundDefs
/-! Uniform translated scalar bounds for the Gaussian and smoothed residuals. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology Matrix ContDiff
variable {p n s k : ℕ} {C D q M b ρ L κ K : ℝ}

private theorem smooth_der {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

private theorem tail_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (off : ∀ x < (0:ℝ), f x = 0) (a R : ℝ) (r1 : 1 ≤ R)
    (eq : ∀ x > R, f x = a * x ^ (-1:ℝ)) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |iteratedDeriv j f x| ≤ C := by
  have cf := hf.continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr (le_top : (j:ℕ∞) ≤ ⊤))
  obtain ⟨T,hT⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=R)).exists_bound_of_continuousOn cf.continuousOn
  have high (m : ℕ) : ∃ c : ℝ, ∀ t > R, iteratedDeriv m f t = c * t^((-1:ℝ)-m) := by
    induction m with
    | zero => exact ⟨a,fun x hx => by simpa using eq x hx⟩
    | succ m ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨c*((-1:ℝ)-m),?_⟩
      intro x hx
      have e : iteratedDeriv m f =ᶠ[𝓝 x] fun t => c * t^((-1:ℝ)-m) :=
        eventually_of_mem (Ioi_mem_nhds hx) (fun t ht => hc t ht)
      have xp : 0 < x := by linarith
      rw [iteratedDeriv_succ,e.deriv_eq,
        ((hasDerivAt_rpow_const (p:=(-1:ℝ)-m) (Or.inl xp.ne')).const_mul c).deriv,
        Nat.cast_succ,show (-1:ℝ)-((m:ℝ)+1)=-1-m-1 by ring]
      ring
  obtain ⟨c,hc⟩ := high j
  have low (m : ℕ) : ∀ x < (0:ℝ), iteratedDeriv m f x = 0 := by
    induction m with
    | zero => exact fun x hx => by simpa using off x hx
    | succ m ih =>
      intro x hx
      have e : iteratedDeriv m f =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
        eventually_of_mem (Iio_mem_nhds hx) (fun t ht => ih t ht)
      rw [iteratedDeriv_succ,e.deriv_eq]
      simp
  have le := (abs_nonneg c).trans (le_max_right T _)
  refine ⟨max T |c|,le,?_⟩
  intro x
  rcases lt_or_ge x 0 with lo|lo
  · rwa [low j x lo,abs_zero]
  rcases le_or_gt x R with hi|hi
  · exact (show |iteratedDeriv j f x| ≤ T from hT x ⟨lo,hi⟩).trans (le_max_left ..)
  rw [hc x hi,abs_mul,abs_of_nonneg (rpow_nonneg lo _)]
  apply le_trans _ (le_max_right ..)
  exact mul_le_of_le_one_right (abs_nonneg _)
    (rpow_le_one_of_one_le_of_nonpos (r1.trans hi.le) (by linarith [Nat.cast_nonneg (α:=ℝ) j]))

def ratio28 (t : ℝ) := deriv Shield.denom t / Shield.denom t

theorem ratio28_smooth : ContDiff ℝ ∞ ratio28 :=
  (smooth_der Shield.smooth).div Shield.smooth (fun x => (Shield.pos x).ne')

theorem ratio28_bound (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |iteratedDeriv j ratio28 t| ≤ C := by
  refine tail_bound ratio28_smooth ?_ (1/2) 1 le_rfl ?_ j
  · intro x hx
    have e : Shield.denom =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      change t < 0 at ht
      rw [Shield.denom,Shield.low (by linarith : t ≤ 1/4),sqrt_one]
    rw [ratio28,e.deriv_eq]; simp
  intro x hx
  have xp : 0 < x := by linarith
  have e : Shield.denom =ᶠ[𝓝 x] sqrt := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact Shield.exact_sqrt t (by change 1 < t at ht; linarith)
  rw [ratio28,e.deriv_eq,e.eq_of_nhds,(Real.hasDerivAt_sqrt xp.ne').deriv,
    rpow_neg_one]
  have sp := (sqrt_pos_of_pos xp).ne'
  field_simp
  nlinarith [sq_sqrt xp.le]

theorem clamp28_bound (s j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |iteratedDeriv j (clamp s) t| ≤ C := by
  have cf := (clamp_smooth s).continuous_iteratedDeriv j
    (WithTop.coe_le_coe.mpr (le_top : (j:ℕ∞) ≤ ⊤))
  let R := (s:ℝ)+1
  obtain ⟨T,hT⟩ := (isCompact_Icc (a:=-R) (b:=R)).exists_bound_of_continuousOn cf.continuousOn
  have off (m : ℕ) : ∀ x : ℝ, R < |x| → iteratedDeriv m (clamp s) x = 0 := by
    induction m with
    | zero => simpa using (fun x (h : R < |x|) => clamp_off s x h.le)
    | succ m ih =>
      intro x hx
      have e : iteratedDeriv m (clamp s) =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
        eventually_of_mem (continuous_abs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hx))
          (fun t ht => ih t ht)
      rw [iteratedDeriv_succ,e.deriv_eq]; simp
  refine ⟨max T 0,le_max_right ..,?_⟩
  intro x
  rcases le_or_gt |x| R with hx|hx
  · exact (show |iteratedDeriv j (clamp s) x| ≤ T from hT x (abs_le.mp hx)).trans (le_max_left ..)
  rw [off j x hx,abs_zero]
  exact le_max_right ..

private theorem compose28 (L : State p →L[ℝ] ℝ) (op : ∀ v, |L v| ≤ ‖v‖)
    (a : ℝ) {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f) (k : ℕ)
    (b : ∀ j ≤ k, ∀ t, |iteratedDeriv j f t| ≤ C)
    {u : ℝ} (le : |u| * C ≤ D) :
    Reg k D (fun x => u * f (L x + a)) := by
  have cp : 0 ≤ C := (abs_nonneg _).trans (b 0 (Nat.zero_le _) 0)
  induction k generalizing u D f with
  | zero =>
    exact ⟨(continuous_const.mul (sm.continuous.comp (L.continuous.add continuous_const))).measurable,
      fun x => by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left
        (show |f (L x + a)| ≤ C by simpa using b 0 le_rfl (L x + a)) (abs_nonneg _)).trans le⟩
  | succ k ih =>
    have hd (x : State p) := (((sm.differentiable (by simp) (L x + a)).hasDerivAt.comp_hasFDerivAt
      x (L.hasFDerivAt.add_const a)).const_mul u)
    refine ⟨?_,fun x => (hd x).differentiableAt,?_⟩
    · intro x
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (show |f (L x+a)| ≤ C by simpa using b 0 (Nat.zero_le _) (L x+a))
        (abs_nonneg _)).trans le
    intro v
    have eq : dir (fun x => u * f (L x + a)) v =
        fun x => (u*L v) * deriv f (L x + a) := by
      funext x
      have e := (hd x).fderiv
      unfold dir
      simp only [Function.comp_def] at e
      rw [e,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
      ring
    rw [eq]
    apply ih (smooth_der sm)
    · intro j hj t
      rw [← iteratedDeriv_succ']
      exact b _ (by omega) t
    rw [abs_mul,mul_right_comm]
    exact mul_le_mul le (op v) (abs_nonneg _) ((mul_nonneg (abs_nonneg _) cp).trans le)


theorem scalar_reg (p s k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : State p, ∀ j : Fin p,
    Reg k C (fun u : State p => clamp s (u.1 j)) ∧
    Reg k C (fun u : State p => deriv (clamp s) (u.1 j)) ∧
    Reg k C (fun u : State p => deriv Shield.denom (u.2 j + w.2 j) / Shield.denom (u.2 j + w.2 j)) := by
  choose A an ha using clamp28_bound s
  choose B bn hb using ratio28_bound
  let C := 1 + (∑ j ∈ range (k+2), A j) + ∑ j ∈ range (k+1), B j
  have a0 := sum_nonneg (s:=range (k+2)) (fun j _ => an j)
  have b0 := sum_nonneg (s:=range (k+1)) (fun j _ => bn j)
  have c1 : 1 ≤ C := by unfold C; linarith
  have ba (j : ℕ) (hj : j ≤ k+1) (t : ℝ) : |iteratedDeriv j (clamp s) t| ≤ C := by
    have h := single_le_sum (f:=A) (s:=range (k+2)) (fun i _ => an i) (a:=j) (mem_range.mpr (by omega))
    exact (ha j t).trans (by unfold C; linarith)
  have bb (j : ℕ) (hj : j ≤ k) (t : ℝ) : |iteratedDeriv j ratio28 t| ≤ C := by
    have h := single_le_sum (f:=B) (s:=range (k+1)) (fun i _ => bn i) (a:=j) (mem_range.mpr (by omega))
    exact (hb j t).trans (by unfold C; linarith)
  refine ⟨C,c1,?_⟩
  intro w j
  let L : State p →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (Vec p) (Vec p))
  let R : State p →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ (Vec p) (Vec p))
  have lo (v : State p) : |L v| ≤ ‖v‖ := (norm_le_pi_norm v.1 j).trans (norm_fst_le v)
  have ro (v : State p) : |R v| ≤ ‖v‖ := (norm_le_pi_norm v.2 j).trans (norm_snd_le v)
  have one : |(1:ℝ)| * C ≤ C := by simp
  refine ⟨?_,?_,?_⟩
  · simpa only [add_zero,one_mul] using compose28 L lo 0 (clamp_smooth s) k
      (fun i hi => ba i (by omega)) one
  · have b (i : ℕ) (hi : i ≤ k) (t : ℝ) : |iteratedDeriv i (deriv (clamp s)) t| ≤ C := by
      rw [← iteratedDeriv_succ']; exact ba _ (by omega) t
    simpa only [add_zero,one_mul] using compose28 L lo 0 (smooth_der (clamp_smooth s)) k b one
  · simpa only [one_mul] using compose28 R ro (w.2 j) ratio28_smooth k bb one

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.scalar_reg
