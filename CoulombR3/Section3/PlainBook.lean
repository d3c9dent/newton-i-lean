import CoulombR3.Section3.PlainCap
import CoulombR3.Section3.CoordinatesOptions
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

lemma group_of_high {S : Set (Fin n)} {L : Layout S} {R : SimpleGraph S}
    {u : Rates S} {Z : Finset (Sym2 S)} {l : List (Move S)} {e : Sym2 S}
    (b : Book L R u Z i l j) (m : e ∈ covered l) (t : M < u.mass e)
    (small : ∀ k < j, u.lo k ≤ M ∧ u.hi k ≤ M) :
    ∃ k, u.chord k e := by
  induction b with
  | nil => simp at m
  | @cons i j a l z _ b ih =>
    rcases Finset.mem_union.mp m with m|m
    · obtain ⟨v,y⟩ := small i (by rw [b.length]; omega)
      cases a with
      | weak f =>
        have eq : e = f := Finset.mem_singleton.mp m
        subst f; exact (t.not_ge (le_trans z v)).elim
      | ordinary f d =>
        have eq : e = f := Finset.mem_singleton.mp m
        subst f
        simp only [Check] at z
        exact (t.not_ge (z.1.trans y)).elim
      | group E => exact ⟨i,z e m⟩
    exact ih m small

lemma available (slot : i ≤ r.g) (np : 1 ≤ P.N)
    (l : j < r.J) :
    P.N^(-r.lo i j) ≤ P.N^r.ζ ∧ P.N^(r.hi i j) ≤ P.N^r.ζ := by
  obtain ⟨_,_,_,t⟩ := Pins.Powers.tests r.g r.ha r.p
  obtain ⟨a,_,_,_,b,_⟩ := t i slot j l
  change 0 < r.lo i j at a
  change r.hi i j < r.p.lam/10 at b
  exact ⟨Real.rpow_le_rpow_of_exponent_le np (by linarith [r.hz,r.p.hlam_pos]),
    Real.rpow_le_rpow_of_exponent_le np (by linarith [r.hz,r.p.hlam_pos])⟩

lemma designated (permit : Permit r B A b₀ k hn hc m₀) (np : 1 ≤ P.N)
    {e : Sym2 H.verts} (p : Given H m₀ = some e) :
    cost B A H hn hc e ≤ P.N^r.ζ := by
  cases m₀ with
  | plain => contradiction
  | specified J ξ opt =>
    change SeedInfo r B A b₀ k hn hc J opt at permit
    obtain ⟨f,h,rfl⟩ := Option.map_eq_some_iff.mp p
    exact (permit.ask f h).2.trans (Real.rpow_le_rpow_of_exponent_le np
      (by linarith [r.hz,r.p.hlam_pos]))
theorem reduction_high (slot : i ≤ r.g) (np : 1 ≤ P.N)
    (permit : Permit r B A b₀ k hn hc m₀) (s : Result r B A k i hn hc m₀ q) :
    High H.coe q.tree (cost B A H hn hc) (P.N^r.ζ) := by
  intro x l u v h b no
  have out : s(u,v) ∈ q.order.π.omitted := by
    by_contra z
    exact no (s.sub.1 (deleteEdges_adj.mpr ⟨h,z⟩))
  have mem : s(u,v) ∈ covered q.order.moves := by
    rw [Order.moves,covered_append]
    rcases Finset.mem_union.mp out with a|a
    · exact Finset.mem_union_left _ a
    rcases Finset.mem_union.mp a with a|a
    · have d := designated permit np (e:=s(u,v))
        (by rw [← s.choice]; simpa using a)
      exact (d.not_gt (l.trans b)).elim
    exact Finset.mem_union_right _ a
  have book := s.gen.record.full.book rfl s.gen.sound.blank.rooted
  obtain ⟨j,E,t,p,_⟩ := group_of_high book mem (l.trans b)
    (fun j h => available slot np (h.trans_le s.gen.sound.drop.len))
  apply Coordinates.around t.loop t.mem
  intro i j m ne
  have d : q.tree.Adj i j := edgeSet_mono s.sub.1 (p _ m ne)
  exact (show (above q.tree (cost B A H hn hc) x).Adj i j from
    ⟨d,b.trans_le (t.least _ m ne)⟩).reachable

end
end CoulombR3.Section3.FirstEquality
