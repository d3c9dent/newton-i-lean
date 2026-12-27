import NewtonI.Pins.SyncMoment
import NewtonI.Pins.PaperTimes
/-! Both variants of the time integral give the same input to the
deterministic moment estimates, including the replaced coordinate. -/
open SimpleGraph MeasureTheory Set Filter Function
open scoped ENNReal Topology Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
open Trial Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section3 CoulombR3.Section3.Pins
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section2.Sync NewtonI.Forest
namespace SyncPin
variable {A : Cover.Family} {R S : Trial A} {H : (Complete A.n).Subgraph}
  {C : Finset (Sym2 H.verts)} {e f : Sym2 H.verts} {bg : Background}
  {i j : ℕ} {a t : ℝ}

open PinLedger
variable {Mp : ℕ} {B : ℝ} {p : Plan H} {u : PairId A.n → ℝ}

lemma in_graph (v : p.Valid bg R) (m : f ∈ p.paths) :
    embedEdge H f ∈ H.edgeSet := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,inside,_⟩ := v
  have sub : p.U ≤ H.coe := SimpleGraph.deleteEdges_le _
  exact embed_mem_edgeSet (edgeSet_mono sub (inside m))

lemma read_mid (P : R.Prescribed Mp) (m : f ∈ p.paths)
    (ht : u (embedEdge H f) ∈ R.goodQ bg P (p.iq R) (embedEdge H f))
    (hi : ¬ R.G.isolated R.L (edgeOf R H f))
    (hw : R.G.star (edgeOf R H f) ≤ R.N ^ (-R.L.a/2)) :
    u (embedEdge H f) ∈ R.interquartile (edgeOf R H f) :=
  R.goodQ_subset_interquartile bg P (p.iq R) (e:=embedEdge H f)
    ⟨Finset.mem_image_of_mem _ m,hi,hw⟩ ht

lemma in_support {t : ℝ} {e : PairId A.n} (ok : t ∉ pairException R (d2 bg) e) :
    t ∈ edgeSupport R (R.label e) := by
  by_contra h
  exact ok (Or.inl (Or.inl (Or.inl (Or.inl h))))

lemma kept (p : Plan H) (f : Sym2 H.verts) (hf : f ∈ p.U.edgeSet) :
    embedEdge H f ∈ H.edgeSet :=
  embed_mem_edgeSet (edgeSet_mono (show p.U ≤ H.coe from deleteEdges_le _) hf)

theorem read_time (s : R.Stopped) (P : R.Prescribed Mp) (v : p.Valid bg R)
    (ht : u ∈ admissible H A.T R.P.sample B (clockBudget bg Mp)
      (pairException R (d2 bg)) (R.goodQ bg P (p.iq R))) :
    AtTime R bg H p u :=
  ⟨fun _ he => in_support (ht.1 _ he).2,
    fun f he => Or.inl (ht.1 _ (kept p f he)).2,
    fun f he ha => R.pin_strong_centre P (p.iq R) s ha (ht.1 _ (kept p f he)).1,
    fun _ m => (ht.1 _ (in_graph v m)).2,
    fun _ m => read_mid P m (ht.1 _ (in_graph v m)).1⟩

theorem read_traverse (s : R.Stopped) (P : R.Prescribed Mp) (v : p.Valid bg R)
    (b : R.PinFacts bg p.i) {l : PairId A.n} (hd : R.deep (R.label l))
    (ht : u ∈ admissible H A.T R.P.sample B (clockBudget bg Mp)
      (pairException R (d2 bg)) (fun e => if e = l then R.traverse s hd
        else R.goodQ bg P (p.iq R) e)) :
    AtTime R bg H p u := by
  refine ⟨fun _ he => in_support (ht.1 _ he).2,fun f he => Or.inl (ht.1 _ (kept p f he)).2,
    ?_,fun _ m => (ht.1 _ (in_graph v m)).2,?_⟩
  · suffices g : ∀ e ∈ H.edgeSet, R.G.angle R.L (R.label e) →
        |max (u e) 0 - R.G.τ (R.label e)| ≤ A.b ^ centrePow bg * R.G.h (R.label e) from
      fun f he a => g _ (kept p f he) a
    intro e he ha
    have h := (ht.1 _ he).1
    by_cases eq : e = l
    · subst e
      simp only [ite_true, eq_self] at h
      have hk : 241 ≤ A.b ^ centrePow bg := by
        refine le_trans (show (241:ℝ) ≤ A.b by linarith only [b.base]) ?_
        exact le_self_pow₀ (by linarith only [b.base]) (by unfold centrePow; omega)
      exact pos_part_center_le (R.G.nearest _).1 (R.traverse_centre s hd h hk)
    · simp only [eq, ite_false] at h
      exact R.pin_strong_centre P (p.iq R) s ha h
  · intro f m hi hw
    have ne : embedEdge H f ≠ l := by
      intro eq
      exact hi (show R.G.isolated R.L (R.label (embedEdge H f)) from eq.symm ▸ hd.1.1)
    have h := (ht.1 _ (in_graph v m)).1
    simp only [ne, ite_false] at h
    exact read_mid P m h hi hw

lemma forest_floor (v : p.Valid bg R) (m : f ∈ H.coe.edgeSet)
    (np : f ∉ p.M.edgeSet) :
    R.N ^ (-(1/3:ℝ)+pinLevels bg p.i) ≤ R.G.Q (edgeOf R H f) := by
  refine (v.2.1 _ (embed_mem_edgeSet m)).resolve_left ?_
  intro h
  rw [v.2.2.1] at np
  apply np
  induction f using Sym2.inductionOn with
  | _ x y => exact ⟨(show H.coe.Adj x y from m).ne, m, h⟩

end SyncPin
end
end NewtonI.Physical

