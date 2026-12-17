import PopulationAssembly
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal symmDiff
noncomputable section
namespace SelfNormalized.FaceDeletion
open SelfNormalized.Deletion SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.PopulationAssembly SelfNormalized.EndpointVariance
set_option maxHeartbeats 500000

private theorem cut_meas (τ:ℝ) : Measurable (truncate τ) := by
  unfold truncate;exact measurable_id.ite (measurableSet_le measurable_id.abs measurable_const) measurable_const

def marks (τ : ℝ) := {x:ℝ | τ < |x|}
private theorem marks_meas (τ : ℝ) : MeasurableSet (marks τ) := measurableSet_lt measurable_const measurable_id.abs

def decision {m : ℕ} (D : Set ℝ) (f : ℝ→ℝ) : Set (Fin m→ℝ) := {x | root (fun i=>f (x i))∈D}
private theorem dec_meas {m : ℕ} {D : Set ℝ} {f : ℝ→ℝ} (dm : MeasurableSet D) (fm : Measurable f) :
    MeasurableSet (decision (m:=m) D f) := dm.preimage (measurable_root.comp (measurable_pi_lambda _ (fun i=>fm.comp (measurable_pi_apply i))))

/-- Strict and weak faces (and their complements) require the same cost. The decision
must be constant below t. Using √(t²−1) for the strict comparison bypasses atoms at t,
and the retained m-row threshold becomes √(t²−2). -/
theorem scalar_face {m : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ t : ℝ) (D : Set ℝ)
    (ht : 2≤t) (stable : ∀ y<t, ∀ z<t, y∈D ↔ z∈D) :
    (iid μ (m+1)).real (decision D id ∆ decision D (truncate τ)) ≤
      (m+1 : ℕ)*μ.real (marks τ)*((iid μ m).real {y | sqrt (t^2-2)<root y}+
       (iid μ m).real {y | sqrt (t^2-2)<root (fun i=>truncate τ (y i))}) := by
  let B := marks τ
  let u := sqrt (t^2-1)
  have pos : 0≤t^2-1 := by nlinarith
  have ub : 1<u := by dsimp [u];exact (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  have ut : u<t := by dsimp [u];exact (Real.sqrt_lt' (by linarith)).mpr (by linarith)
  have ue : sqrt (u^2-1)=sqrt (t^2-2) := by dsimp [u];rw [sq_sqrt pos];congr 1;ring
  let mark := fun x : Fin (m+1)→ℝ => ∃ i,x i∈B
  let Z := fun (f:ℝ→ℝ) => {x : Fin (m+1)→ℝ | mark x ∧ u < root (fun i=>f (x i))}
  have sub : decision D id ∆ decision D (truncate τ) ⊆ Z id ∪ Z (truncate τ) := by
    intro x hd
    have ne : ¬ (root x∈ D ↔ root (fun i=>truncate τ (x i))∈D) := by
      rcases hd with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact fun H=>hb (H.mp ha)
      · exact fun H=>hb (H.mpr ha)
    have markx : mark x := by
      by_contra! un
      have same : (fun i=>truncate τ (x i))=x := by
        funext i;unfold truncate;exact if_pos (le_of_not_gt (fun h=>un ⟨i,h⟩))
      exact ne (by rw [same])
    rcases lt_or_ge (root x) t with left|left
    · have right : t≤root (fun i=>truncate τ (x i)) := le_of_not_gt (fun r=> ne (stable _ left _ r))
      exact Or.inr ⟨markx,ut.trans_le right⟩
    · exact Or.inl ⟨markx,ut.trans_le left⟩
  have H (f:ℝ→ℝ) (fm : Measurable f) : iid μ (m+1) (Z f) ≤
      ((m+1:ℕ):ℝ≥0∞)*μ B*iid μ m {y | sqrt (t^2-2)<root (fun i=>f (y i))} := by
    simpa [Z,mark,ue] using marked_transformed_tail μ B (marks_meas τ) f fm ub
  have est := (measure_mono (μ:=iid μ (m+1)) sub).trans ((measure_union_le (μ:=iid μ (m+1)) (Z id) (Z (truncate τ))).trans (add_le_add (H id measurable_id) (H (truncate τ) (cut_meas τ))))
  have er := ENNReal.toReal_mono (by finiteness) est
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at er
  simpa [measureReal_def,ENNReal.toReal_mul,B,mul_add] using er

/-- Converts the two m-row moderate-deviation bounds to a weighted face cost, with
no p in its constant and no condition on the distribution of the other coordinates. -/
theorem scalar_face_relative {m : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ t : ℝ) (D : Set ℝ)
    (ht : 2≤t) (stable : ∀ y<t, ∀ z<t, y∈D ↔ z∈D) (K : ℝ) (hK : 0≤K)
    (tails : ∀ f∈({id,truncate τ} : Set (ℝ→ℝ)),
       (iid μ m).real {y | sqrt (t^2-2)<root (fun i=>f (y i))} ≤ K*gaussianTail (sqrt (t^2-2))) :
    (iid μ (m+1)).real (decision D id ∆ decision D (truncate τ)) ≤
      (4*exp 1*K)*((m+1 : ℕ)*μ.real (marks τ))*gaussianTail t := by
  have tt := gaussian_tail_after_deletion (t:=t) (k:=2) (by linarith) (by nlinarith)
  norm_num at tt
  have l := (tails id (by simp)).trans (mul_le_mul_of_nonneg_left tt hK)
  have r := (tails (truncate τ) (by simp)).trans (mul_le_mul_of_nonneg_left tt hK)
  have z := scalar_face (m:=m) μ τ t D ht stable
  apply z.trans
  have a0 : 0≤((m+1:ℕ):ℝ)*μ.real (marks τ) := by positivity
  have h := mul_le_mul_of_nonneg_left (add_le_add l r) a0
  convert h using 1;ring

/-- Without a tail estimate, the same-sample coupling costs at most one marginal deletion
probability per observation. This handles all central faces, independently of atoms. -/
theorem central {m : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ : ℝ) (D : Set ℝ) :
    (iid μ (m+1)).real (decision D id ∆ decision D (truncate τ)) ≤ (m+1 : ℕ)*μ.real (marks τ) := by
  classical
  let B := marks τ
  let S := fun i : Fin (m+1) => {x : Fin (m+1)→ℝ | x i∈B}
  have sm (i : Fin (m+1)) : (iid μ (m+1)).real (S i)=μ.real B := by
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) i
    have eq : S i=(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1)=>ℝ) i) ⁻¹' (B ×ˢ univ) := by ext x;simp [S]
    rw [eq,measureReal_def,mp.measure_preimage ((marks_meas τ).prod MeasurableSet.univ).nullMeasurableSet,Measure.prod_prod];simp [measureReal_def,B]
  have inc : decision D id ∆ decision D (truncate τ) ⊆ ⋃ i,S i := by
    intro x hx;by_contra fail
    have eq : (fun i=>truncate τ (x i))=x := by funext i;exact if_pos (le_of_not_gt fun h=>fail (mem_iUnion.mpr ⟨i,h⟩))
    change x∈({z | root z∈D} \ {z | root (fun i=>truncate τ (z i))∈D}) ∪ _ at hx
    rcases hx with ⟨hl,hr⟩|⟨hr,hl⟩
    · apply hr;simpa only [mem_setOf_eq,eq] using hl
    · apply hl;change root x∈D;change root (fun i=>truncate τ (x i))∈D at hr; rwa [eq] at hr
  exact (measureReal_mono inc).trans ((measureReal_iUnion_fintype_le S).trans_eq (by simp [sm,nsmul_eq_mul,B]))

def signed (b:Bool) (x:ℝ) := if b then -x else x

def col {p:ℕ} (j:Fin p) (b:Bool) (x:Vec p) := signed b (x j)
private theorem col_meas {p:ℕ} (j:Fin p) (b:Bool) : Measurable (col j b) := by
  cases b
  · exact measurable_pi_apply j
  · exact (measurable_pi_apply j).neg
private theorem signed_root {m:ℕ} (b:Bool) (x:Fin m→ℝ) : root (fun i=>signed b (x i))=signed b (root x) := by
  cases b <;> simp [signed,root,Finset.sum_neg_distrib,neg_div]
private theorem signed_cut (b:Bool) (τ x:ℝ) : truncate τ (signed b x)=signed b (truncate τ x) := by
  cases b <;> simp [signed,truncate];split_ifs <;> simp

def clipped {m p:ℕ} (τ:ℝ) (x:Rows m p) : Vec p := fun j=>root (fun i=>truncate τ (x i j))

private theorem union_cases {Ω ι:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ] [Fintype ι]
    (A B : ι→Set Ω) :
    |μ.real (⋂ i,A i)-μ.real (⋂ i,B i)| ≤ ∑ i,μ.real (A i ∆ B i) := by
  classical
  have S (A B : ι→Set Ω) : (⋂ i,A i) ⊆ (⋂ i,B i) ∪ ⋃ i, A i ∆ B i := by
    intro x hx;by_cases h:x∈⋂ i,B i
    · exact Or.inl h
    · right;rw [mem_iInter] at h;push_neg at h;obtain ⟨i,hi⟩:=h
      exact mem_iUnion.mpr ⟨i,Or.inl ⟨mem_iInter.mp hx i,hi⟩⟩
  have sub (A B : ι→Set Ω) : μ.real (⋂ i,A i) ≤ μ.real (⋂ i,B i)+∑ i,μ.real (A i ∆ B i) :=
    (measureReal_mono (S A B)).trans ((measureReal_union_le ..).trans (add_le_add_left (measureReal_iUnion_fintype_le _) _))
  have s := sub B A
  simp_rw [symmDiff_comm (B _) (A _)] at s
  exact abs_sub_le_iff.mpr ⟨by linarith [sub A B], by linarith⟩

/-- Exact union bound on real iid rows projected onto the signed faces of the rectangle.
`rep` only specifies which signed open or closed half-lines encode its coordinate intervals.
All scalar couplings on the right use the actual signed marginal row laws. -/
theorem sample_to_cut {p m:ℕ} {ι:Type*} [Fintype ι] (P:RowLaw p) (I:Fin p→Set ℝ)
    (D : ι→Set ℝ) (j : ι→Fin p) (s : ι→Bool) (τ:ℝ)
    (dme : ∀i,MeasurableSet (D i))
    (rep : ∀v:Vec p, v∈box I ↔ ∀i,signed (s i) (v (j i))∈D i) :
    |rectangleMass P m (box I) - (rowArray m P).real {x | clipped τ x∈box I}| ≤
      ∑ i, (iid ((P : Measure (Vec p)).map (col (j i) (s i))) m).real
        (decision (D i) id ∆ decision (D i) (truncate τ)) := by
  classical
  let M := rowArray m P
  letI : IsProbabilityMeasure M := Measure.pi.instIsProbabilityMeasure _
  let z := fun i (x : Rows m p) => fun l=>col (j i) (s i) (x l)
  let A := fun i=>z i ⁻¹' decision (D i) id
  let B := fun i=>z i ⁻¹' decision (D i) (truncate τ)
  have eA : {x : Rows m p | (fun j=>component x j)∈box I} = ⋂ i,A i := by
    ext x;rw [mem_setOf_eq,rep,mem_iInter];apply forall_congr';intro i
    change signed (s i) (root (fun l=>x l (j i)))∈ D i ↔ root (fun l=>signed (s i) (x l (j i)))∈D i
    rw [signed_root]
  have eB : {x : Rows m p | clipped τ x∈box I} = ⋂ i,B i := by
    ext x;rw [mem_setOf_eq,rep,mem_iInter];apply forall_congr';intro i
    change signed (s i) (root (fun l=>truncate τ (x l (j i))))∈D i ↔
      root (fun l=>truncate τ (signed (s i) (x l (j i))))∈D i
    simp_rw [signed_cut,signed_root]
  have e (i:ι) : M.real (A i ∆ B i) = (iid ((P:Measure (Vec p)).map (col (j i) (s i))) m).real
      (decision (D i) id ∆ decision (D i) (truncate τ)) := by
    have H := measurePreserving_pi (fun _ : Fin m=>(P:Measure (Vec p)))
      (fun _=>(P:Measure (Vec p)).map (col (j i) (s i))) (fun _=>(col_meas (j i) (s i)).measurePreserving _)
    have hs := (dec_meas (m:=m) (dme i) measurable_id).symmDiff (dec_meas (dme i) (cut_meas τ))
    exact H.measureReal_preimage hs.nullMeasurableSet
  change |M.real {x | (fun j=>component x j)∈box I} - M.real {x | clipped τ x∈box I}| ≤ _
  rw [eA,eB];apply (union_cases M A B).trans_eq;exact Finset.sum_congr rfl fun i _=>e i

/-- The exact, uncapped square-root correction recovers the hard-clipped self-normalized
statistic at every sample, including a zero denominator. -/
theorem exact_root_cap {n p:ℕ} (hn:0<n) (τ:ℝ) (x:Rows n p) :
    modifiedStatistic τ CapFourier.root0 x=clipped τ x := by
  funext j
  let u := fun i=>truncate τ (x i j)
  let v := (∑ i:Fin n,(u i^2-1))/(n:ℝ)
  let S := ∑ i:Fin n,u i^2
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have s0 : 0≤S := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have id : 1+v=S/n := by dsimp [v,S];rw [Finset.sum_sub_distrib];simp;field_simp
  have den : 1+v/2+CapFourier.root0 v=sqrt S/sqrt n := by
    unfold CapFourier.root0;rw [id,Real.sqrt_div s0];ring
  change ((∑ i,u i)/sqrt n)/(1+v/2+CapFourier.root0 v)=(∑ i,u i)/sqrt S
  rw [den,div_div_div_cancel_right₀ (sqrt_pos.mpr np).ne']

def centralFactor := exp 4/((sqrt (2*π))⁻¹*exp (-1))
private theorem central_normal {t:ℝ} (ht:0≤t) (hb:t≤2) : 1≤centralFactor*gaussianTail t := by
  have z := gaussian_mass_budget (t:=t) (k:=2) (by nlinarith)
  norm_num only [show (2:ℝ)*2=4 by norm_num] at z
  have nz : 0<(sqrt (2*π))⁻¹*exp (-1) := by positivity
  unfold centralFactor;rw [div_mul_eq_mul_div,le_div_iff₀ nz];linarith

/-- The population retained-rectangle deletion cost through the exact clipped self-normalizer.
The scalar probability inputs concern only the two leave-one-out tails of each far face.
Their domain exceeds the classical n^(1/6) range when all marginal third moments vanish. -/
theorem retained_entries {p m:ℕ} {ι:Type*} [Fintype ι] (P:RowLaw p) (I:Fin p→Set ℝ)
    (D : ι→Set ℝ) (j : ι→Fin p) (s : ι→Bool) (t:ι→ℝ) {τ q M K U:ℝ}
    (tp:0<τ) (q0:0≤q) (M0:0≤M) (kp:0≤K) (mom:momentBound P q M)
    (t0:∀i,0≤t i) (dme : ∀i,MeasurableSet (D i))
    (rep : ∀v:Vec p, v∈box I ↔ ∀i,signed (s i) (v (j i))∈D i)
    (stable : ∀i, ∀ y<t i, ∀ z<t i, y∈D i ↔ z∈D i)
    (marg : ∀i, 2≤t i → ∀ f∈({id,truncate τ} : Set (ℝ→ℝ)),
      let μ := (P:Measure (Vec p)).map (col (j i) (s i))
      (iid μ m).real {y | sqrt ((t i)^2-2)<root (fun l=>f (y l))} ≤ K*gaussianTail (sqrt ((t i)^2-2)))
    (faces : (∑ i, gaussianTail (t i))≤U) :
    |rectangleMass P (m+1) (box I) - (rowArray (m+1) P).real
       {x | modifiedStatistic τ CapFourier.root0 x ∈ box I}| ≤
       max centralFactor (4*exp 1*K)*((m+1:ℕ)*(M/τ^q))*U := by
  classical
  simp_rw [exact_root_cap (Nat.succ_pos m)]
  apply (sample_to_cut P I D j s τ dme rep).trans
  let C := max centralFactor (4*exp 1*K)
  have C0 : 0≤C := le_trans (by positivity) (le_max_right ..)
  have H0 : 0≤((m+1:ℕ):ℝ)*(M/τ^q) := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left faces (mul_nonneg C0 H0))
  rw [Finset.mul_sum];apply Finset.sum_le_sum;intro i _
  let μ := (P:Measure (Vec p)).map (col (j i) (s i))
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map (col_meas (j i) (s i)).aemeasurable
  have fm : μ.real (marks τ)≤M/τ^q := by
    dsimp [μ];rw [map_measureReal_apply (col_meas _ _) (marks_meas τ)]
    have e : (col (j i) (s i))⁻¹' marks τ={x | τ < |x (j i)|} := by
      ext x;cases h:s i <;> simp [marks,col,signed,h]
    rw [e];simpa using CutProjection.projection_deletion P {j i} mom q0 tp
  have pm : 0≤((m+1:ℕ):ℝ)*μ.real (marks τ) := by positivity
  have fg : 0≤gaussianTail (t i) := ENNReal.toReal_nonneg
  have mk := mul_le_mul_of_nonneg_left fm (Nat.cast_nonneg (m+1))
  change (iid μ (m+1)).real _≤C*(((m+1:ℕ):ℝ)*(M/τ^q))*gaussianTail (t i)
  by_cases ht:2≤t i
  · apply (scalar_face_relative μ τ (t i) (D i) ht (stable i) K kp (marg i ht)).trans
    apply mul_le_mul_of_nonneg_right _ fg
    exact mul_le_mul (le_max_right ..) mk pm C0
  · apply (central μ τ (D i)).trans
    have ce := central_normal (t0 i) (le_of_not_ge ht)
    have ge : 1≤C*gaussianTail (t i) := ce.trans (mul_le_mul_of_nonneg_right (le_max_left ..) fg)
    have n := mul_le_mul_of_nonneg_left ge pm
    calc
      _ ≤ ((m+1:ℕ):ℝ)*μ.real (marks τ)*(C*gaussianTail (t i)) := by simpa using n
      _ ≤ (((m+1:ℕ):ℝ)*(M/τ^q))*(C*gaussianTail (t i)) := mul_le_mul_of_nonneg_right mk (mul_nonneg C0 fg)
      _ = _ := by ring

end SelfNormalized.FaceDeletion
end
