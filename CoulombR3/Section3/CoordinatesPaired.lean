import CoulombR3.Section3.CoordinatesData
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

variable {c : Scene H} {e : w.Tiny ε}

variable (u : Prepared e B U M d Z D A k b n)
    (x : Data w B U M ε d Z D A k b c hn hc)
    (x' : Data w B U M ε d Z D A k b c hn hc')
    (o : ∀ i ∉ H.verts, history P 0 i = history Q 0 i)
    (s : c.Legal w)
include u x x' o s

theorem paired_grid :
    Grid (x.pairing x') H c.L c.R (Tree.ht c.forest c.z) c.t (w.variation Z k b)
      B.T ε (w.ν (c.slot+1)) := by
  have T := x.pairing x'
  have m := u.grid c.slot x.valid T H x.phys x'.phys x.chosen x'.chosen (same_dist u x x' o)
  exact structure_grid (T:=T) (B:=B) s.tree (deleteEdges_le _) x.pairs x'.pairs
    ((min_le_left ..).trans (prefix_info x.phys.first).2.2.2)
    (fun j h => le_min (x.times j h) (x'.times j h))
    (fun j h => le_min (x.anchors j h).2 (x'.anchors j h).2) x.tracks m

theorem paid (moms : w.Moments B U M d A k n c.slot)
    (l : w.Account B A k c hn hc) (r : w.Account B A k c hn hc') :
    let T := x.pairing x'
    c.L.Fits (duration P Q) ∧ 1/2 ≤ |(c.L.matrix T.ha T.whole).det| := by
  intro T
  have grid := paired_grid u x x' o s
  obtain ⟨z,hz,f⟩ := u.fb T H x.phys x'.phys x.clean x'.clean x.chosen x'.chosen (same_dist u x x' o)
  have hi : c.slot ≤ w.g := x.valid
  have m := u.costs ⟨c.slot,Nat.lt_succ_of_le hi⟩
  have nn : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨L⟩ := u.pin.lane P x.phys c.slot hi
  have wires := wiring (T:=T) (H:=H) s.tree x.pairs
  have np := structure_forest (T:=T) (B:=B) (U:=U) (p:=w.q c.slot) s.tree
    (deleteEdges_le _) x.pairs x'.pairs x.seen
    (fun j h g => (x.main j h g).trans (x'.main j h g).symm)
  have sz : (edges c.R).card ≤ w.g := by
    rw [x.pairs]
    exact pair_count (by linarith [L.table.large]) (w.mono.antitone (Nat.zero_le _)) x.chosen
  have ldr : Ladder T c.L c.R c.forest B U w.p (w.q c.slot) A M (w.ν (c.slot+1))
      k c.req.sync c.t (powers e c.slot hi) (w.lo c.slot) (w.hi c.slot) (2*w.g:ℕ) (toll w.J) :=
    ⟨fun _ => rfl,fun _ => rfl,m.start,
      moms hn hc hc' H c.t c.req.sync x.phys x'.phys x.allowed x'.allowed,
      wires,⟨_,s.tree.rooted⟩,grid.fit⟩
  exact ⟨grid.fit,(det_bound ldr s.erased s.conv l r x.chosenD x'.chosenD w.active s.sub
    sz grid np L u.hm f hz (x.edge u).2 (x'.edge u).2
    (graph_size (by linarith) u.dp x.chosen) m.stop).2⟩

end Range

end
end CoulombR3.Section3.Coordinates
