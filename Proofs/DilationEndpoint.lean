import EndpointShield
/-! Uniform thresholds, including small sample sizes. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Dilation
open Specification Experiments MeasureTheory Real Filter Finset
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ : ℝ}

variable {b ρ : ℝ}

def Earlier (s p : ℕ) (δ M κ K b ρ : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 0 < n → ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    standardRows P → momentBound P (s+1+δ) M → spectralBounds P κ K →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → projectedGap P p b ρ →
    ∀ B, isRectangle B → |rectangleMass P n B - expansion P A B s n| ≤
      D / (n:ℝ)^(((s:ℝ)-1+δ)/2) * (1+(((s:ℝ)-1+δ)/2)*log n)^((s:ℝ)+1+δ+1)

theorem sharpen (ss : 2 ≤ s) (dp : 0 < δ) (d1 : δ ≤ 1) (m0 : 0 ≤ M)
    (kp : 0 < κ) (Kp : 0 < K) (old : Earlier s p δ M κ K b ρ)
    (short : ShortEstimate p s δ M κ K)
    (mixed : MixedEstimate p s (s+1+δ) M κ K b ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    standardRows P → momentBound P (s+1+δ) M → spectralBounds P κ K →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → projectedGap P p b ρ →
    ∀ B, isRectangle B →
    |rectangleMass P n B - expansion P A B s n| ≤ C / (n:ℝ)^(((s:ℝ)-1+δ)/2) := by
  obtain ⟨D,dpos,prev⟩ := old
  obtain ⟨C,cn,L,hL⟩ := short
  obtain ⟨U,un,hu⟩ := first_weighted p s dp d1 m0 kp Kp
  obtain ⟨V,vn,hv⟩ := mixed
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((hv.and (eventually_ge_atTop (2*s))).and (eventually_ge_atTop 4)).and (eventually_ge_atTop L))
  have big := (hN N le_rfl).1.2
  let a := ((s:ℝ)-1+δ)/2
  let w := (s:ℝ)+1+δ+1
  have sn : 2 ≤ (s:ℝ) := by exact_mod_cast ss
  have an : 0 ≤ a := by unfold a; linarith
  have wn : 0 ≤ w := by unfold w; positivity
  let T := (p:ℝ)*M + ((s:ℝ)+1)*V + U + C
  let R := D*(1+a*log (N:ℝ))^w
  have np : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have ln := log_nonneg np
  have rn : 0 ≤ R := by unfold R; positivity
  have tn : 0 ≤ T := by unfold T; positivity
  refine ⟨1+R+T,by positivity,?_⟩
  intro n hn P A std mom sp fac gap B rect
  have before (k : ℕ) (hk : 0 < k) := prev k hk P A std mom sp fac gap B rect
  by_cases nn : N ≤ n
  · obtain ⟨F,pf,hF⟩ := hL P A std mom sp fac B rect
    have e := combine ss dp d1 big cn dpos.le un vn m0 P A B mom rect before
      (fun k hk => hu k (hN k hk).1.2 P A mom sp fac B rect)
      (fun k hk => (hN k hk).1.1.1 (hN k hk).1.1.2 P A std mom sp fac gap B rect) pf
      (fun k hk => hF k (hN k hk).2) n nn hn
    exact e.trans (div_le_div_of_nonneg_right (show T ≤ 1+R+T by linarith) (by positivity))
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have le : (n:ℝ) ≤ N := by exact_mod_cast (le_of_not_ge nn)
  have lg := log_le_log (zero_lt_one.trans_le n1) le
  have lg0 := log_nonneg n1
  refine (before n hn).trans ?_
  change D / (n:ℝ)^a * (1+a*log (n:ℝ))^w ≤ (1+R+T)/(n:ℝ)^a
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans (b:=R) _ (by linarith)
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left lg an)) wn) dpos.le

end SelfNormalized.FixedEndpoint.Dilation
#print axioms SelfNormalized.FixedEndpoint.Dilation.sharpen
