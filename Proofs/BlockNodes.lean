import BlockTaylor
/-! From local compensated tests to all higher short-sample estimates.
No test is assumed to know the manuscript coefficients. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Block
open Specification Experiments OperatorCylinder Dilation MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ q : ℝ}

/-- The constant and threshold are common over the finitely many orders.
Each c is independent of n. The test G can include zero-mean subtractions. -/
def Tests (p s : ℕ) (δ M κ K : ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    standardRows P → momentBound P (s+1+δ) M → spectralBounds P κ K →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → ∀ B, isRectangle B →
    ∀ j : ℕ, j < s-2 → ∃ c : ℕ → Rows (j+2) p → ℝ,
    ∀ n : ℕ, N ≤ n → ∃ G : Rows (j+2) p → ℝ,
      (∫ x, G x ∂rawSample P (j+2)) =
        (n.choose (j+2):ℝ) * fd (actual P A B n) (j+2) 0 ∧
      Local s D (stepSize n) G c

theorem local_rate (ss : 2 ≤ s) (dp : 0 < δ) (d1 : δ ≤ 1) (kn : 0 ≤ K)
    (np : 0 < n) (P : RowLaw p) (mom : momentBound P (s+1+δ) M)
    {G : Rows r p → ℝ} {c : ℕ → Rows r p → ℝ} (st : Local s K (stepSize n) G c) :
    |(∫ x, G x ∂rawSample P r) -
      ∑ k ∈ range s, stepSize n ^ k * (∫ x, c k x ∂rawSample P r)| ≤
      ((1+(s:ℝ))*K*(1+p*M)^r) / (n:ℝ)^(((s:ℝ)-1+δ)/2) := by
  have sr : (2:ℝ) ≤ s := by exact_mod_cast ss
  have ms : momentBound P (2+((s:ℝ)-1+δ)) M := by
    rwa [show 2+((s:ℝ)-1+δ)=(s:ℝ)+1+δ by ring]
  have h := local_integral (by unfold stepSize; positivity) kn (by linarith) (by linarith)
    (by linarith) P ms st
  have e : stepSize n ^ ((s:ℝ)-1+δ) = ((n:ℝ)^(((s:ℝ)-1+δ)/2))⁻¹ := by
    rw [stepSize,inv_rpow (sqrt_nonneg _),sqrt_eq_rpow,← rpow_mul (Nat.cast_nonneg _)]
    congr 2; ring
  exact h.trans_eq (by rw [e]; ring)

theorem short_of_tests (ss : 2 ≤ s) (dp : 0 < δ) (d1 : δ ≤ 1) (m0 : 0 ≤ M)
    (h : Tests p s δ M κ K) : ShortEstimate p s δ M κ K := by
  obtain ⟨D,dn,N,hN⟩ := h
  let T := (1+(s:ℝ))*D*(1+p*M)^s
  refine ⟨((s-2:ℕ):ℝ)*T,by unfold T; positivity,N+1,?_⟩
  intro P A std mom sp fac B rect
  have hx := hN P A std mom sp fac B rect
  have all (j : ℕ) : ∃ c : ℕ → Rows (j+2) p → ℝ, j < s-2 →
      ∀ n : ℕ, N ≤ n → ∃ G : Rows (j+2) p → ℝ,
        (∫ x, G x ∂rawSample P (j+2)) =
          (n.choose (j+2):ℝ) * fd (actual P A B n) (j+2) 0 ∧ Local s D (stepSize n) G c := by
    by_cases hj : j < s-2
    · obtain ⟨c,hc⟩ := hx j hj
      exact ⟨c,fun _ => hc⟩
    exact ⟨fun _ _ => 0,fun hj' => False.elim (hj hj')⟩
  choose c hc using all
  let b := fun j k => ∫ x, c j k x ∂rawSample P (j+2)
  let F := fun j n => ∑ k ∈ range s, stepSize n ^ k * b j k
  refine ⟨fun n => ∑ j ∈ range (s-2), F j n, sum_poly _ F ?_,?_⟩
  · intro j _
    apply sum_poly s (fun k n => stepSize n ^ k * b j k)
    intro k hk
    simpa using poly_term (r:=0) (s:=s) (by omega) (k:=k) (by omega) (b j k)
  intro n hn
  let a := ((s:ℝ)-1+δ)/2
  have each (j : ℕ) (hj : j ∈ range (s-2)) :
      |(n.choose (j+2):ℝ) * fd (actual P A B n) (j+2) 0 - F j n| ≤ T/(n:ℝ)^a := by
    have js := mem_range.mp hj
    obtain ⟨G,eq,st⟩ := hc j js n (by omega)
    rw [← eq]
    apply (local_rate ss dp d1 dn (by omega) P mom st).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (le_add_of_nonneg_right (by positivity : 0 ≤ (p:ℝ)*M)) (by omega : j+2 ≤ s)) (by positivity)
  rw [Dilation.tail,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum each).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul]; unfold a; ring))

end SelfNormalized.FixedEndpoint.Block
#print axioms SelfNormalized.FixedEndpoint.Block.short_of_tests
