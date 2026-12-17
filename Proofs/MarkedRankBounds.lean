import MarkedScoreBands
import MarkedTableMass
namespace SelfNormalized.MarkedRankBounds
open Finset Real Experiments MarkedRoot MarkedNoise MarkedScoreBands EmpiricalCalibration MarkedCountBands
open scoped Classical
noncomputable section
variable {n:ℕ}[NeZero n]
abbrev root (X:Rows n 1):ℝ:=component X 0
theorem max_eq (X:Rows n 1)(s:Target):maximum s X=coordScore s (root X):=by
 apply le_antisymm
 · exact (maximum_le_iff ..).mpr (fun j=>by rw [Subsingleton.elim j 0])
 · exact ((maximum_le_iff ..).mp le_rfl) 0
theorem good_score (g:Fin n→ℝ)(S:Finset (Fin n)){A t:ℝ}(k:ℕ)(ap:0<A)
 (gg:good g t)(price:t≤(0.001*A)^2)(shift:sqrt n*((k:ℝ)/n)≤0.001):
 bounds k S.card (root (sample g S A ((k:ℝ)/n))):=by
 apply table_score _ _ _ _ ap _ _ shift
 · nlinarith only [gg.1.trans price,sq_abs (∑i,g i),abs_nonneg (∑i,g i),ap]
 · have h:=square₂ g;change (norm₂ g)^2=energy g at h
   nlinarith only [gg.2.trans price,h,pos₂ g,ap]

theorem transfer (g:Fin n→ℝ)(S:Finset (Fin n))(J:Finset ℕ){A t c:ℝ}(ap:0<A)(tp:0<t)
 (price:t≤(0.001*A)^2)(shift:sqrt n*((S.card:ℝ)/n)≤0.001)
 (E:Rows n 1→Prop)(force:∀ (y:Rows n 1)(l:ℕ),l∈J→bounds S.card l (root y)→E y):
 (∑j∈J,mass n S.card j)-2*energy g/t≤empirical (sample g S A c) {y|E y}:=by
 apply MarkedTableMass.lower S J g t tp
 intro r jr gr
 rw [resample]
 exact force _ _ jr (good_score _ _ _ ap gr price shift)

theorem outer_ranks (g:Fin n→ℝ)(S:Finset (Fin n)){A t:ℝ}(sc:S.card=1)(ap:0<A)(tp:0<t)
 (price:t≤(0.001*A)^2)(shift:sqrt n*((S.card:ℝ)/n)≤0.001)(eg:2*energy g/t≤0.005)
 (base:0.85<root (sample g S A 0))
 (m0:(0.91:ℝ)<∑j∈({0,1,2}:Finset ℕ),mass n 1 j)
 (m1:(0.55:ℝ)<∑j∈({1,2}:Finset ℕ),mass n 1 j):
 let X:=sample g S A 0
 0.9≤leftRank .upper X ∧ 0.54≤leftRank .absolute X:=by
 intro X
 constructor
 · have h:=transfer (c:=0) g S {0,1,2} ap tp price shift (fun y=>maximum .upper y<maximum .upper X) (by
     intro y l jl b
     rw [max_eq,max_eq];change root y<root X
     rw [sc] at b
     simp only [mem_insert,mem_singleton] at jl
     rcases jl with rfl|rfl|rfl
     · linarith [b.2.1 ⟨rfl,rfl⟩]
     · linarith [(abs_lt.mp (b.2.2.1 ⟨rfl,rfl⟩)).2]
     · linarith [(b.2.2.2.1 ⟨rfl,rfl⟩).2])
   rw [sc] at h;change _≤empirical (sample g S A 0) _;dsimp only [X] at *;linarith
 · have h:=transfer (c:=0) g S {1,2} ap tp price shift (fun y=>maximum .absolute y<maximum .absolute X) (by
     intro y l jl b
     rw [max_eq,max_eq];change |root y| < |root X|
     rw [sc] at b;simp only [mem_insert,mem_singleton] at jl
     have z:0.85<root X:=base
     rw [abs_of_pos (by linarith:0<root X)]
     rcases jl with rfl|rfl
     · linarith [b.2.2.1 ⟨rfl,rfl⟩]
     · obtain ⟨u,v⟩:=b.2.2.2.1 ⟨rfl,rfl⟩
       rw [abs_of_pos (by linarith:0<root y)];linarith)
   rw [sc] at h;change _≤empirical (sample g S A 0) _;dsimp only [X] at *;linarith
end
end SelfNormalized.MarkedRankBounds
#print axioms SelfNormalized.MarkedRankBounds.outer_ranks
