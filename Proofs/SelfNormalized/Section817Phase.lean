import SelfNormalized.Section817Powers
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

theorem small_exp (z:ℂ) (hz:z.re=0) :
    ‖Complex.exp z-1‖≤2*‖z‖ ∧ ‖Complex.exp z-1-z‖≤3*‖z‖^2 := by
  by_cases le:‖z‖≤1
  · exact ⟨Complex.norm_exp_sub_one_le le,(Complex.norm_exp_sub_one_sub_id_le le).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))⟩
  have l:1≤‖z‖:=le_of_not_ge le
  have q:‖Complex.exp z-1‖≤1+1:=by
    simpa [Complex.norm_exp,hz] using norm_sub_le (Complex.exp z) 1
  exact ⟨by linarith,(norm_sub_le ..).trans (by nlinarith only [q,l])⟩

variable {α:Type*} [MeasurableSpace α]

def modulate (u f:α→ℂ) (y:α) := Complex.exp (u y)*f y

omit [MeasurableSpace α] in
theorem mod_norm (u f:α→ℂ) (iu:∀y,(u y).re=0) (y:α) :
    ‖modulate u f y‖=‖f y‖ := by simp [modulate,norm_mul,Complex.norm_exp,iu]

theorem mod_meas {u f:α→ℂ} (um:Measurable u) (fm:Measurable f) :
    Measurable (modulate u f) := by unfold modulate;fun_prop

def mean (P:ProbabilityMeasure α) (f:α→ℂ) := ∫y,f y ∂(P:Measure α)

theorem increment (P:ProbabilityMeasure α) (f g z u:α→ℂ)
    (fm:Measurable f) (fb:∀x,‖f x‖≤1) (gm:Measurable g) (gb:∀x,‖g x‖≤1)
    (zi:Integrable z (P:Measure α)) (zz:mean P z=0)
    (um:Measurable u) (iu:∀y,(u y).re=0) (ui:Integrable u (P:Measure α)) (uz:mean P u=0)
    {w:α→ℝ} {T A B D:ℝ} (c:Charge (P:Measure α) w T)
    (an:0≤A) (bn:0≤B) (dn:0≤D)
    (ca:∀x,3*‖u x‖^2+2*‖u x‖*‖even (f x) (g x)-1‖ ≤ A*w x)
    (cb:∀x,2*‖u x‖*‖odd (f x) (g x)‖ ≤ B*w x)
    (cd:∀x,‖odd (f x) (g x)-z x‖ ≤ D*w x) :
    let x:=mean P (modulate u f)-mean P f
    let y:=mean P (modulate u g)-mean P g
    ‖even x y‖≤A*T ∧ ‖odd x y‖≤B*T ∧ ‖odd (mean P f) (mean P g)‖≤D*T := by
  let μ:Measure α:=P
  have ii (f:α→ℂ) (fm:Measurable f) (fb:∀x,‖f x‖≤1) :
      Integrable f μ ∧ Integrable (modulate u f) μ:=by
    refine ⟨(integrable_const _).mono' fm.aestronglyMeasurable (ae_of_all _ fb),?_⟩
    exact (integrable_const (1:ℝ)).mono' (mod_meas um fm).aestronglyMeasurable
      (ae_of_all _ fun x=> (mod_norm u f iu x).le.trans (fb x))
  obtain ⟨fi,ff⟩:=ii f fm fb
  obtain ⟨gi,gg⟩:=ii g gm gb
  let h:=fun y=>modulate u f y-f y
  let k:=fun y=>modulate u g y-g y
  have hi:Integrable h μ:=ff.sub fi
  have ki:Integrable k μ:=gg.sub gi
  have a:=norm_price c (fun x=>even (h x) (k x)-u x) an (by
    intro x
    have eq:even (h x) (k x)-u x=Complex.exp (u x)-1-u x+
        (Complex.exp (u x)-1)*(even (f x) (g x)-1):=by unfold h k modulate even;ring
    dsimp only;rw [eq]
    obtain ⟨l,r⟩:=small_exp (u x) (iu x)
    refine (norm_add_le ..).trans ?_
    rw [norm_mul]
    exact (add_le_add r (mul_le_mul_of_nonneg_right l (norm_nonneg _))).trans (ca x))
  have b:=norm_price c (fun x=>odd (h x) (k x)) bn (by
    intro x
    have eq:odd (h x) (k x)=(Complex.exp (u x)-1)*odd (f x) (g x):=by unfold h k modulate odd;ring
    dsimp only;rw [eq,norm_mul]
    exact (mul_le_mul_of_nonneg_right (small_exp (u x) (iu x)).1 (norm_nonneg _)).trans (cb x))
  have d:=norm_price c (fun x=>odd (f x) (g x)-z x) dn cd
  have i1:Integrable (fun x=>(h x+k x)/2) μ:=(hi.add ki).div_const _
  have i2:Integrable (fun x=>(f x-g x)/2) μ:=(fi.sub gi).div_const _
  unfold mean at uz zz
  simp only [even] at a
  simp only [odd] at b d
  erw [integral_sub i1 ui,integral_div,integral_add hi ki,uz,sub_zero] at a
  erw [integral_div,integral_sub hi ki] at b
  erw [integral_sub i2 zi,integral_div,integral_sub fi gi,zz,sub_zero] at d
  unfold mean
  rw [←integral_sub ff fi,←integral_sub gg gi]
  exact ⟨a,b,d⟩


theorem tensor_mean (n:ℕ) (P:ProbabilityMeasure α) (f:α→ℂ) :
    (∫x,tensor f x ∂sample P n)=(mean P f)^n := by
  let μ:Measure α:=P
  let ms:=fun _:Fin n=>(⟨μ⟩:MeasureSpace α)
  have id:=@integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _=>α) (fun _=>f) ms
    (fun _=>inferInstanceAs (SigmaFinite μ))
  change (∫x:Fin n→α,∏j,f (x j) ∂sample P n)=∏_:Fin n,mean P f at id
  simpa only [prod_const,card_univ,Fintype.card_fin] using id

theorem averaged (n:ℕ) (P:ProbabilityMeasure α) {f g:α→ℂ}
    (fm:Measurable f) (fb:∀x,‖f x‖≤1) (gm:Measurable g) (gb:∀x,‖g x‖≤1) :
    (∫x,observed f g x ∂sample P n)=even ((mean P f)^n) ((mean P g)^n) := by
  have ok (f:α→ℂ) (fm:Measurable f) (fb:∀x,‖f x‖≤1) :
      Integrable (tensor f) (sample P n):=by
    have m:Measurable (tensor f (n:=n)):=by unfold tensor;fun_prop
    exact (integrable_const _).mono' m.aestronglyMeasurable (ae_of_all _ (tensor_norm f fb))
  unfold observed even
  rw [integral_div,integral_add (ok f fm fb) (ok g gm gb),tensor_mean,tensor_mean]

omit [MeasurableSpace α] in
theorem mod_observed (n:ℕ) (u f g:α→ℂ) (x:Fin n→α):
    Complex.exp (∑i,u (x i))*observed f g x =
      observed (modulate u f) (modulate u g) x:=by
  simp only [observed,even,tensor,modulate,prod_mul_distrib,Complex.exp_sum]
  ring

def attenuation (P:ProbabilityMeasure α) (f g u:α→ℂ) :=
  max (max ‖mean P f‖ ‖mean P g‖)
      (max ‖mean P (modulate u f)‖ ‖mean P (modulate u g)‖)

theorem attenuation_le (P:ProbabilityMeasure α) {f g u:α→ℂ} (fb:∀x,‖f x‖≤1)
    (gb:∀x,‖g x‖≤1) (iu:∀y,(u y).re=0) : attenuation P f g u ≤ 1 :=
  max_le (max_le (unit_int _ _ fb) (unit_int _ _ gb))
    (max_le (unit_int _ _ (fun y=>(mod_norm u f iu y).le.trans (fb y)))
      (unit_int _ _ (fun y=>(mod_norm u g iu y).le.trans (gb y))))

theorem attenuation_nn (P:ProbabilityMeasure α) (f g u:α→ℂ): 0≤attenuation P f g u :=
  le_max_of_le_left (le_max_of_le_left (norm_nonneg _))

end OrdinaryWildThreeHalves.EvenFit.Motion
