import SelfNormalized.Section835Pairs
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

open WildCountSupport.Specification (correl)
variable {M κ : ℝ} {P : ProbabilityMeasure (Fin p → ℝ)}
variable {x y : Rows n p}

def crossTotal (x : Rows n p) (j k : Fin p) := ∑ i,x i j*x i k
def massPair (x : Rows n p) (j k : Fin p) :=
  ((n:ℝ)+rowFourth x j)+(n+rowFourth x k)

theorem cross_identity [NeZero n] (x : Rows n p) (j k : Fin p) :
    crossTotal (centered x) j k = crossTotal x j k - rawTotal x j * rawTotal x k / n := by
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  let a := rawTotal x j / n
  let b := rawTotal x k / n
  change (∑ i,(x i j-a)*(x i k-b)) = _
  simp_rw [mul_sub,sub_mul,sum_sub_distrib,←sum_mul,←mul_sum]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold a b rawTotal crossTotal
  field_simp

theorem pass_centering [NeZero n] {w : ℝ} (j k : Fin p)
    (mean : ∀ i,(rawTotal y i ^ 2/n)^2 ≤ C*D*(n+rowFourth x i))
    (cross : (crossTotal y j k-w)^2 ≤ A*D*massPair x j k) :
    (crossTotal (centered y) j k-w)^2 ≤ 2*(A+C)*D*massPair x j k := by
  have h : (rawTotal y j * rawTotal y k / n)^2 ≤ C*D*massPair x j k := by
    have a : (rawTotal y j * rawTotal y k / n)^2 =
        (rawTotal y j ^ 2/n)*(rawTotal y k ^ 2/n) := by ring
    rw [a]
    unfold massPair
    nlinarith only [mean j,mean k,sq_nonneg (rawTotal y j^2/n - rawTotal y k^2/n),
      sq_nonneg (rawTotal y j^2/n),sq_nonneg (rawTotal y k^2/n)]
  rw [cross_identity]
  nlinarith only [cross,h,sq_nonneg (crossTotal y j k-w+rawTotal y j*rawTotal y k/n)]

theorem observed_pair [NeZero n] (data : dataClass P M κ K) (mn : 0 ≤ M) (dp : 0 < D)
    (dn : D ≤ n) (g : x ∉ originalBad M D) (u : x ∉ pairBad P M D) (j k : Fin p) :
    (crossTotal (centered x) j k - n*correl P j k)^2 ≤
      2*(100*(2+3*M)+80000)*D*massPair x j k := by
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have no : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  refine pass_centering j k ?_ ?_
  · intro i
    have h : rawTotal x i ^2 ≤ 100*D*(1+n*1+rawEnergy x i) :=
      le_of_not_gt (fun b => g (Set.mem_iUnion.mpr ⟨i,Or.inl b⟩))
    have nn : 0 ≤ rawEnergy x i := sum_nonneg (fun _ _ => sq_nonneg _)
    have sh : rawTotal x i ^2 ≤ 200*D*(n+rawEnergy x i) := by
      linarith only [h,mul_le_mul_of_nonneg_right no dp.le,mul_nonneg dp.le nn]
    exact (small_mean dp np dn sh (energy_cs x i)).trans_eq (by ring)
  have m := (cross_moment data j k).2.2.2.2
  let f := crossScore P j k
  have h : (∑ i,f (x i))^2 ≤ 100*D*(1+n*M+∑ i,f (x i)^2) :=
    le_of_not_gt (fun b => u (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨k,b⟩⟩))
  have e : (∑ i, f (x i)) = crossTotal x j k - n*correl P j k := by
    unfold f crossScore crossTotal
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have a : ∑ i,f (x i)^2 ≤ rowFourth x j + rowFourth x k + n*(2*M) := by
    have v (i) : f (x i)^2 ≤ (x i j)^4+(x i k)^4+2*M := by
      unfold f crossScore
      nlinarith only [m,sq_nonneg ((x i j)^2-(x i k)^2),
        sq_nonneg (x i j*x i k+correl P j k)]
    have b := sum_le_sum (s:=univ) (fun i _ => v i)
    rwa [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  rw [e] at h
  refine h.trans ?_
  rw [show 100*(2+3*M)*D*massPair x j k = 100*D*((2+3*M)*massPair x j k) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have nn (l) : 0 ≤ rowFourth x l := sum_nonneg (fun _ _ => by positivity)
  unfold massPair
  linarith only [a,no,nn j,nn k,mul_nonneg mn (nn j),mul_nonneg mn (nn k),mul_nonneg mn np.le]

#print axioms observed_pair
end OrdinaryWildThreeHalves.Calibration.Endpoints
