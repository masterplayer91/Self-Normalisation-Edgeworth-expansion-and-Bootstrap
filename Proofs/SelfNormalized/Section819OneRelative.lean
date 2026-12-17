import SelfNormalized.Section819OneSingle
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

theorem relative (wgt:weightClass ν B) (bn:0≤B) (match3:Matches ν)
    (z d:ℂ) {m:ℝ} (hp:‖tangentWildFactor ν z d‖≤m) (hg:‖G z d‖≤m) :
    let r := (B+1)*radius z d
    ‖tangentWildFactor ν z d - G z d*(1+skew z d)‖ ≤ m*(K*r^4) ∧
    ‖tangentWildFactor ν z d - G z d‖ ≤ m*(2*(K*r^3)) ∧
    ‖skew z d‖ ≤ K*r^3 := by
  intro r
  have rn:=rnon z d
  have mn:0≤m:=(norm_nonneg _).trans hp
  have rb:B*radius z d ≤ r:=mul_le_mul_of_nonneg_right (by linarith) rn
  have rr:radius z d ≤ r:=le_mul_of_one_le_left rn (by linarith)
  have rp:=rn.trans rr
  have ss:‖skew z d‖≤2*r^3:=(skew_le z d).trans (by gcongr)
  have sk:=ss.trans (mul_le_mul_of_nonneg_right Kpos (pow_nonneg rp 3))
  have aux : 5≤tangentTaylorConstant 2 := by
    unfold tangentTaylorConstant;exact le_add_of_nonneg_left (by positivity)
  have big:4≤K:=by
    have e1:1≤exp 1:=Real.one_le_exp (by norm_num)
    unfold K;nlinarith only [e1,mul_le_mul (by linarith:2≤exp 1+4+tangentTaylorConstant 2)
      e1 (by norm_num) (by linarith:0≤exp 1+4+tangentTaylorConstant 2)]
  by_cases h:r≤1
  · have s:=rr.trans h
    have c:=core_le z d
    have u:=c.trans (pow_le_one₀ rn s)
    have lower : 1 ≤ m * exp 1 := by
      rw [G,Complex.norm_exp] at hg
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hg (exp_nonneg _))
      rw [←Real.exp_add]; apply one_le_exp
      linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans u)).1]
    have lowerK : exp 1 + 4 + tangentTaylorConstant 2 ≤ m*K := by
      have ll:=mul_le_mul_of_nonneg_left lower
        (show 0≤exp 1+4+tangentTaylorConstant 2 by linarith [exp_pos 1])
      unfold K;nlinarith only [ll,mn]
    have eg:‖G z d-(1+core z d)‖≤r^4:=by
      rw [G,show Complex.exp (core z d)-(1+core z d) =
         Complex.exp (core z d)-1-core z d by ring]
      refine (Complex.norm_exp_sub_one_sub_id_le u).trans ?_
      exact (pow_le_pow_left₀ (norm_nonneg _) (c.trans
        (pow_le_pow_left₀ rn rr 2)) 2).trans_eq (by ring)
    have eg1:‖G z d-1‖≤2*r^2:=by
      rw [show G z d-1 = G z d-(1+core z d)+core z d by ring]
      refine (norm_add_le ..).trans ?_
      linarith [pow_le_pow_of_le_one rp h (by decide:2≤4),pow_le_pow_left₀ rn rr 2]
    have a:=(single_small wgt match3 (rb.trans h)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg bn rn) rb 4) (by positivity))
    have beta : ‖tangentWildFactor ν z d - G z d*(1+skew z d)‖ ≤ m*(K*r^4) := by
      rw [show tangentWildFactor ν z d - G z d*(1+skew z d) =
        tangentWildFactor ν z d - (1+core z d+skew z d) - (G z d-(1+core z d))
        -(G z d-1)*skew z d by ring]
      refine (norm_sub_le ..).trans ((add_le_add_right (norm_sub_le ..) _).trans ?_)
      rw [norm_mul]
      linarith only [a,eg,mul_le_mul eg1 ss (norm_nonneg _) (by positivity),
        mul_le_mul_of_nonneg_right (by linarith : exp 1+9 ≤ m*K) (pow_nonneg rp 4),
        pow_le_pow_of_le_one rp h (by decide:4≤5)]
    refine ⟨beta,?_,sk⟩
    rw [show tangentWildFactor ν z d - G z d =
      tangentWildFactor ν z d-G z d*(1+skew z d)+G z d*skew z d by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul]
    linarith only [beta,mul_le_mul hg sk (norm_nonneg _) mn,
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one rp h (by decide:3≤4)) (mul_nonneg mn Kn)]
  · have h1:=le_of_not_ge h
    have ht:=one_le_pow₀ h1 (n:=3)
    have hf:=pow_le_pow_right₀ h1 (by decide:3≤4)
    have l3:4 ≤ K*r^3:=big.trans (le_mul_of_one_le_right Kn ht)
    refine ⟨?_,?_,sk⟩
    · refine (norm_sub_le ..).trans ((add_le_add_right hp _).trans ?_)
      rw [norm_mul]
      refine (add_le_add_left (mul_le_mul hg (norm_add_le (1:ℂ) _)
        (norm_nonneg _) mn) _).trans ?_
      rw [norm_one]; conv_lhs => lhs; rw [←mul_one m]
      rw [←mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right big (pow_nonneg rp 4)]) mn
    · exact (norm_sub_le ..).trans ((add_le_add hp hg).trans
        ((by ring : m+m=m*2).le.trans (mul_le_mul_of_nonneg_left (by linarith) mn)))

end OrdinaryWildThreeHalves.EvenFit.One
