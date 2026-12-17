import SelfNormalized.Section817FitDirect
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

theorem large_l2 [NeZero p] {D:Fin k→Vec p} {Δ:Table k}
    {t S:ℝ} (kp:0<κ) (du:∀j,energy (D j)≤1/κ)
    (c1:∀j l,|Δ j l|≤S) (c2:∀j,|t| * |Δ j j|≤S) (ks:k≤p) (cap:1≤S):
    FitL2 (fitSigned D Δ t) ((2*S*(fitNormBase κ * (p:ℝ)^3))^2):=by
  let E:Table k:=fun i j=>Δ i j/S
  have sp:=zero_lt_one.trans_le cap
  have u₁ (j l):|E j l|≤1:=by
    unfold E
    rw [abs_div,abs_of_pos sp]
    exact (div_le_one sp).mpr (c1 ..)
  have u₂ (j):|t| * |E j j|≤1:=by
    unfold E
    rw [abs_div,abs_of_pos sp,←mul_div_assoc]
    exact (div_le_one sp).mpr (c2 ..)
  have f:=fit_signed_l2 kp du u₁ u₂ ks
  have unit : FitL2 (fun _ : Vec p => 1) 1 := ⟨memLp_const _,by simp⟩
  have id : fitSigned D Δ t=fun y=>S*fitSigned D E t y+(1-S)*1:=by
    funext y
    unfold fitSigned E
    have expn (a b c d:ℝ): S*(1+(b+c))+(1-S)*1=1+(a+d) ↔ S*b+S*c=a+d :=by
      constructor <;> intro e <;> linarith
    symm
    rw [expn]
    congr 1
    · rw [mul_sum];apply sum_congr rfl; intro j _;rw [mul_sum]
      apply sum_congr rfl; intro l _
      field_simp; ring
    · rw [mul_sum];apply sum_congr rfl; intro j _
      field_simp; ring
  rw [id]
  apply ((f.smul S).add (unit.smul (1-S))).mono
  have np:1≤fitNormBase κ:=by
    unfold fitNormBase
    exact Real.one_le_sqrt.mpr (by linarith only [show 0≤4*((1/κ)^2*fitH^2+(1/κ)*fitH^2) by positivity])
  have pp:1≤(p:ℝ):=by exact_mod_cast NeZero.pos p
  have low:=one_le_mul_of_one_le_of_one_le np (one_le_pow₀ (n:=3) pp)
  have h: (1-S)^2≤S^2:=by linarith
  have e:=mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) low) (sq_nonneg S)
  linarith only [e,h]

theorem large_entry [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (A:Fin k→Vec p) (J:Fin k↪Fin p)
    (fac:∀j l,(∑i,A j i*A l i)=pop J P j l) (x:Rows n p) {b:ℝ} (bp:0<b) (bu:b≤1)
    (keep:∀j,x∉omittedColumn b (J j)) (j l:Fin k):
    |(raw J x - pop J P) j l| ≤ 2*n :=by
  have np:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have y (i:Fin n) (h:Fin k):|x i (J h)|≤√n:=by
    have e:=keep h
    unfold omittedColumn at e
    exact (retained_observation_bound _ e i).trans
      ((div_le_self (by positivity) (Real.one_le_sqrt.mpr (logSize_ge_one n p))).trans
      (mul_le_of_le_one_left (sqrt_nonneg _) bu))
  have r: |raw J x j l| ≤ n :=by
    unfold raw
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n)]
    apply (div_le_iff₀ (zero_lt_one.trans_le np)).mpr
    refine (abs_sum_le_sum_abs ..).trans ?_
    refine (sum_le_sum (g:=fun _=>(n:ℝ)) ?_).trans_eq (by simp)
    intro i _
    rw [abs_mul]
    exact (mul_le_mul (y i j) (y i l) (abs_nonneg _) (sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (Nat.cast_nonneg _))
  have q:|pop J P j l|≤1:=by
    rw [←fac]
    have d (h): (∑ i,A h i * A h i)=1:=(fac h h).trans (pop_diag data J h)
    have u:(∑ i,A j i * A l i) ≤1:=by
      have g:=sum_nonneg (s:=univ) fun i _=>sq_nonneg (A j i-A l i)
      simp only [sub_sq, mul_assoc (2:ℝ),sum_add_distrib,sum_sub_distrib,←mul_sum] at g
      have z (h): (∑ i,A h i^2)=1:=by simpa only [sq] using d h
      linarith only [g,z j,z l]
    have v: -1≤(∑i,A j i*A l i):=by
      have g:=sum_nonneg (s:=univ) fun i _=>sq_nonneg (A j i+A l i)
      simp only [add_sq,mul_assoc (2:ℝ),sum_add_distrib,←mul_sum] at g
      have z (h): (∑ i,A h i^2)=1:=by simpa only [sq] using d h
      linarith only [g,z j,z l]
    exact abs_le.mpr ⟨v,u⟩
  exact (abs_sub ..).trans ((add_le_add r q).trans (by linarith))

end OrdinaryWildThreeHalves.EvenFit
end
