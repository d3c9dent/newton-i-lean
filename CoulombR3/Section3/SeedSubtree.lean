import CoulombR3.Section3.SeedSeal
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Reduction.Blocks Layout
namespace Replay
variable {V : Set (Fin n)} {M : SimpleGraph V} {L : Layout V}
  {W : Type} [Fintype W] {D R : SimpleGraph W} {f : W → V} {d : V → ℕ}
  {o : Option R.ConnectedComponent} {S J B : Finset (Live D R)} {e g : Live D R}
  {v w : R.ConnectedComponent} {x y : W}
attribute [local instance high] liveEq

open Sync
variable {i j g₀ k : ℕ} {N δ : ℝ} {a₀ b₀ α β : ℕ → ℝ} {μ : Sym2 W → ℝ}
    {q : Sym2 W → ℝ → ℝ} {C : Finset (Sym2 W)} {T : Finset (Live D R)}
    {D' F' : SimpleGraph W} {Z : Finset (Sym2 V)}

variable {rate : Rates V} {z : W → W} {A : List (Sym2 W)}

theorem from_inside_internal (c : Chart M f R none) (h : L.Rooted M d)
    (u : Limits D R μ q N δ g₀ k rate.lo rate.hi α β)
    (ex : Export D (D.deleteEdges {e | e ∈ A}) f μ q N α k rate)
    {p : Option (Sym2 W)} (s : InsideTrace D R μ q N rate.lo rate.hi α i p A z)
    (nd : A.Nodup) (cnt : i+A.length < 2*g₀)
    (keep : R ≤ D.deleteEdges {e | e ∈ A}) (law : RowMap L D R f A z) :
    ∃ l, Manual L M rate ∅ i l (i+l.length) ∧ l.length ≤ A.length ∧
      (p.map (Sym2.map f)).toFinset ∪ covered l = lift f A ∧
      Internal D f l ∧ ∀ e, p.map (Sym2.map f) = some e → e ∉ covered l := by
  cases p with
  | some e =>
    obtain ⟨J,rfl,s⟩ := s
    have eq : (D.deleteEdges {e}).deleteEdges {g | g ∈ J} =
        D.deleteEdges {g | g ∈ e::J} := by ext; simp
    have sub : R ≤ D.deleteEdges {e} := by rw [← eq] at keep; exact keep.trans (deleteEdges_le _)
    have t := ex.smaller (show D.deleteEdges {e} ≤ D from deleteEdges_le _)
    rw [← eq] at t
    rw [List.nodup_cons] at nd
    obtain ⟨l,b,m,n,int⟩ := from_sealed_internal c h (u.delete (deleteEdges_le _) sub) t s nd.2
      (by simp only [List.length_cons] at cnt; omega) (law.head e)
    refine ⟨l,b,n.trans (Nat.le_succ _),by simp [m],?_,?_⟩
    · intro a b t
      obtain ⟨g,mem,eq⟩ := int a b t
      exact ⟨g,edgeSet_mono (deleteEdges_le _) mem,eq⟩
    intro a r
    rw [Option.map_some,Option.some.injEq] at r
    subst a
    rw [m]
    exact fun z => nd.1 ((List.mem_map_of_injective (Sym2.map.injective c.inj)).mp
      (List.mem_toFinset.mp z))
  | none =>
    rcases s with s|⟨rank,e,rfl,high,C,m,l,p,w⟩
    · obtain ⟨a,b,m,n,int⟩ := from_sealed_internal c h u ex s nd cnt.le law
      exact ⟨a,b,n,by simp [m],int,by simp⟩
    have hi : i < 2*g₀ := by omega
    have card := u.high hi l (fun g t => by
      by_cases n : g = e
      · rwa [n]
      exact high.trans_le (p _ t n).2)
    have chord := ex.chord i e C m l ((u.prof i hi).2.2.2.1.trans_lt high)
      (by simpa only [List.mem_singleton,Set.ofPred_eq_eq_singleton] using p) w card
    refine ⟨[Move.group {Sym2.map f e}],?_,by simp,by simp [Move.edges,lift],by simp [Internal],by simp⟩
    exact .cons (approve_group (by simpa using chord)) (by simp) (.nil _)

end Replay

end
end CoulombR3.Section3.Coordinates
