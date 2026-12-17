import SelfNormalized.Section818SingletonDef
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Scatter
set_option maxHeartbeats 1400000
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
variable {n p k : ℕ} {M κ U Q L z s t D : ℝ} {P:ProbabilityMeasure (Vec p)}
  {A:Matrix (Fin p) (Fin p) ℝ}

theorem gram_centered [NeZero n] [NeZero p] {m : ℝ}
    (mean : |m| ≤ Q*√(logSize n p)/√n) (ru : rate n p ≤ 1) :
    m^2 ≤ Q^2 := by
  have dp := logSize_ge_one n p
  have dn := zero_le_one.trans dp
  have rn : 0 ≤ rate n p := by unfold rate;positivity
  have rh := pow_le_one₀ rn ru (n:=2)
  rw [rate_squared] at rh
  have pl : logSize n p/n≤1 := (div_le_div_of_nonneg_right
    (show logSize n p ≤ logSize n p^3 by
      simpa only [pow_one] using pow_le_pow_right₀ dp (show 1 ≤ (3:ℕ) by decide))
    (Nat.cast_nonneg n)).trans rh
  have mg := pow_le_pow_left₀ (abs_nonneg _) mean 2
  rw [sq_abs,div_pow,mul_pow,sq_sqrt dn,sq_sqrt (Nat.cast_nonneg n),mul_div_assoc] at mg
  exact mg.trans (mul_le_of_le_one_right (sq_nonneg _) pl)

theorem gram_fourth [NeZero n] (J : Fin 1 → Fin p) (x:Rows n p) (j:Fin 1)
    (dn:0 ≤ D) :
    D^2*(∑i,centeredDesign J x i j^4) ≤
      fourthCoef 1 (1*(1+(1:ℝ))*√D)/n * blockFourth J x := by
  have s : (∑i,centeredDesign J x i j^4) ≤ 16*blockFourth J x/n := by
    have q:=design_fourth J x
    rw [Nat.cast_one,mul_one] at q
    refine (sum_le_sum (s:=univ) (f:=fun i=>centeredDesign J x i j^4) (g:=fun i=>size (centeredDesign J x i)^4) (fun i _ => by
      simp only [size,energy]
      rw [show (√(∑ l,centeredDesign J x i l^2))^4=
        ((√(∑ l,centeredDesign J x i l^2))^2)^2 by ring,sq_sqrt (by positivity)]
      convert pow_le_pow_left₀ (sq_nonneg _) (single_le_sum (f:=fun l=>centeredDesign J x i l^2)
        (fun _ _=>sq_nonneg _) (mem_univ j)) 2 using 1
      ring)).trans q
  let V:=1*(1+(1:ℝ))*√D
  have lb : 16*D^2 ≤ fourthCoef 1 V := by
    have f : V^4=16*D^2 := by
      unfold V
      rw [mul_pow,show (√D)^4=((√D)^2)^2 by ring,sq_sqrt dn]
      ring
    unfold fourthCoef
    rw [Nat.cast_one,mul_one,f]
    have a:1≤K+K^2*(V^2*(2*1)) := (le_trans (by norm_num: (1:ℝ)≤2) Kpos).trans
      (le_add_of_nonneg_right (by positivity))
    exact (le_mul_of_one_le_left (by positivity) a).trans
      (le_mul_of_one_le_right (by have := Kn;positivity) (by norm_num))
  refine (mul_le_mul_of_nonneg_left s (sq_nonneg D)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right lb (Nat.cast_nonneg n)) (block_nn J x))
  ring

theorem bill_width [NeZero n] [NeZero p] (data:dataClass P M κ U)
    (J:Fin 1→Fin p) (x:Rows n p) (j:Fin 1)
    (mean:|av J x j|≤Q*√(logSize n p)/√n) (ru:rate n p≤1) :
    logSize n p * bill (logSize n p) (fun i=>centeredDesign J x i j) ≤
      gramPrice Q * width (1*(1+(1:ℝ))*√(logSize n p)) (pop J P) J x := by
  let D:=logSize n p
  let m:=av J x j
  let v:=raw J x j j - 1
  have dh : 1≤D := logSize_ge_one n p
  have dn := zero_le_one.trans dh
  have q : m^2≤Q^2 := gram_centered mean ru
  have e : m^2 ≤ energy (av J x) :=
    single_le_sum (f:=fun i=>av J x i ^2) (fun _ _=>sq_nonneg _) (mem_univ j)
  have hd : v^2 ≤ total (raw J x-pop J P) := by
    let R := raw J x - pop J P
    have o : R j j = v := by simp only [R,v, Pi.sub_apply,pop_diag data]
    rw [←o]
    exact (single_le_sum (f:=fun i=>R j i^2) (fun _ _=>sq_nonneg _) (mem_univ j)).trans
      (single_le_sum (f:=fun l=>∑i,R l i^2) (fun _ _=>sum_nonneg (fun _ _=>sq_nonneg _)) (mem_univ j))
  have rawEq : (∑i,centeredDesign J x i j ^ 2)-1 = v - m^2 := by
    simp_rw [sq,cross_center,Pi.sub_apply,outer]
    unfold v m
    ring
  let V:=1*(1+(1:ℝ))*√D
  have ps : V^2 = 4*D := by unfold V; rw [mul_pow,sq_sqrt dn]; ring
  have pq : V^4 = 16*D^2 := by rw [show V^4=(V^2)^2 by ring,ps];ring
  have h1 : D*2*v^2 ≤ gramPrice Q*((2+16*V^4)*total (raw J x-pop J P)) := by
    have u : D*2≤2+16*V^4 := by rw [pq]; nlinarith [sq_nonneg (D-1)]
    exact (mul_le_mul u hd (sq_nonneg _) (by positivity)).trans
      (le_mul_of_one_le_left (mul_nonneg (by positivity) (total_nn _)) (gramPrice_one Q))
  have h2 : D*2*(m^2)^2 ≤ gramPrice Q*((16*V^2)*energy (av J x)) := by
    have qg : m^2 ≤ gramPrice Q := q.trans (le_add_of_nonneg_left zero_le_one)
    rw [ps]
    have g:=mul_le_mul_of_nonneg_left
      (mul_le_mul qg e (sq_nonneg _) ((sq_nonneg _).trans qg)) dn

    linarith only [g, mul_nonneg dn (sq_nonneg (m^2))]
  have h3 := (gram_fourth J x j dn).trans (le_mul_of_one_le_left
    (mul_nonneg (div_nonneg (fourth_nn ..) (Nat.cast_nonneg _)) (block_nn ..)) (gramPrice_one Q))
  unfold bill width
  rw [rawEq]
  change D*((v-m^2)^2+D*(∑ i,centeredDesign J x i j^4)) ≤
    gramPrice Q * (fourthCoef 1 V/n*blockFourth J x+(2+16*V^4)*total (raw J x-pop J P)+
      16*V^2*energy (av J x))
  change D^2*(∑i,centeredDesign J x i j^4) ≤ gramPrice Q*(fourthCoef 1 V/n*blockFourth J x) at h3
  linear_combination h1+h2+h3 + (mul_nonneg dn (sq_nonneg (v+m^2)))

end OrdinaryWildThreeHalves.EvenFit.Scatter
