import CoulombR3.Section3.CoordinatesCombine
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


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
attribute [local irreducible] wide levels fine size

namespace Range
variable {w : Range} {ε : ℝ}

open Replay CoulombR3.Section3.Coordinates.Tree Reduction.Blocks
variable {π : Plan H.verts} {M₀ : SimpleGraph H.verts} {z : H.verts → H.verts}
    {r₀ : H.verts → ℝ} {S : Set (Sym2 (Fin n))} {F₀ : SimpleGraph H.verts}

variable {b₀ : ℝ} {I : Full n} {J : H.coe.Subgraph} {η : ℝ}

variable {c : Order H} {X : List (Sym2 H.verts)}

variable {Y : List (Sym2 J.verts)} {P₀ : List (Sym2 H.verts)}
    {zi : J.verts → J.verts} {o : J.verts} {p : Option (Sym2 J.verts)}
attribute [local instance high] Replay.liveEq

structure SeedInfo (w : Range) (B : ExtendedBackground) (A b₀ : ℝ) (k : ℕ)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (J : H.coe.Subgraph)
    (p : Option (Sym2 J.verts)) : Prop where
  done : OKSeed w B A b₀ k hn hc J
  present : ∀ e ∈ H.edgeSet, e ∉ (J.map H.hom).edgeSet → ¬ H.spanningCoe.IsBridge e →
    P.N^(-(4*w.α)) ≤ Pins.weight B A (labels hn hc e)
  ask : ∀ e, p = some e → e ∈ cyclic J.coe ∧ cost B A H hn hc (embedEdge J e) ≤ P.N^(2*w.p.lam)

variable (a₁ : w.Assets B A b₀ k i H hn hc) (s : w.SeedInfo B A b₀ k hn hc J p)
include a₁ s

lemma seed_result (o : J.verts) :
    SeedResult H.coe J o (w.blk H hn hc i) (cost B A H hn hc) (w.aCut P i) (w.bCut P i)
      (w.lo i) (PinMoment.clocks B A H hn hc) P.N w.g p := by
  obtain ⟨Z,rfl,_,_,t⟩ := a₁.reduce
  obtain ⟨I,η,u,r⟩ := s.done
  exact t I J η u r (fun e m => s.present e m.1 m.2.1 m.2.2) o p s.ask

theorem seed_end (F : SimpleGraph H.verts) :
    ∃ η, EndData J (w.blk H hn hc i) (cost B A H hn hc) (PinMoment.clocks B A H hn hc)
      P.N w.δ' η w.α b₀ w.g k (w.price B A k i H F hn hc) (w.lo i) (w.hi i) := by
  obtain ⟨I,η,u,r⟩ := s.done
  exact ⟨η,a₁.limits,w.ha,transfer_seed J w.ha r,fun e h =>
    (Real.rpow_lt_rpow_of_exponent_lt a₁.limits.hn u).trans (a₁.force e h).2,
    fun j hj => ⟨(a₁.values hj).1,(a₁.values hj).2.1,rfl⟩⟩

omit a₁ in
lemma SeedInfo.pr : ∀ e, p = some e → e ∈ J.coe.edgeSet :=
  fun e r => (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp (s.ask e r).1).1

end Range

end
end CoulombR3.Section3.Coordinates
