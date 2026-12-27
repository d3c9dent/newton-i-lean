import CoulombR3.Section3.ChordOne
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.NearAngle
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {D₁ : Full n} {j₁ : ℕ}

variable (num : Numbers r θ η) (ix : Indices r b₀ θ k i j) (et : 0 < η)
    (occ : Occurrence r B A b₀ η (r.lo i j) (r.hi i j) k hn hc I₀ D₁ S₀)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pb : lim r.g k η ≤ b) (pr : FirstEquality.Prepared r B A D₀ Z M₀ hn hc)
    (pres : Pressure U P B A) (lic : Licensed r U P B A)
    (sample : Sample n (minR r B) (sizeR r B) B.T B.Tbar A)
    (bd : TreeVolume.Bounded r B A n) (ok : Scale r B A P)
    (fl : trials r ≤ (n:ℝ)^θ)
    (en : allFees r B data.field A (trials r) (VelocityTest.limit r k η) n ≤ power n θ)

variable (cl : r.Clocks B U bM) (fk : K ≠ ⊤)
    (seq : ∀ᶠ n : ℕ in atTop, Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)

variable {e f : LocalEdge P} {F₁ : PulseProfile P e.left e.right}
  {h : Mount a} {Y : Full n} {l' : ℕ} {s' t' Q D₂ : ℝ}

def reserve (a : Route r H) (B : ExtendedBackground) (A : ℝ)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) : Pins.Request n :=
  ⟨a.i,Reduction.edges (a.J.map H.hom),
    fun j => Pins.mid B A (labels hn hc j),a.q.order.paths⟩

include vc pb in
lemma legal (tab : Pins.Timetable P B U r.base A d bM)
    (g : Grown r B A b₀ η k (labels hn hc) I₀ (a.J.map H.hom)) :
    a.Legal B U A k b hn hc (reserve a B A hn hc) := by
  refine ⟨rfl,rfl,a.slot,vc.1.gap,(card_edges _).trans_le
    (g.done.2.2.2.2.1.trans pb),?_⟩
  intro j _ _
  have u := qualify (tab.law (labels hn hc j)) (1/4) (3/4) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨u.1,u.2,fun _ => Subset.rfl⟩

lemma given (m : e₀ ∈ (a.J.map H.hom).edgeSet) :
    e₀ ∈ (reserve a B A hn hc).prescribed := (Set.Finite.mem_toFinset _).mpr m

lemma absent (cy : loopSet ⊤ S₀) (sub : (↑S₀ : Set _) ⊆ (a.J.map H.hom).edgeSet) :
    ∃ w, loose a w := by
  by_contra! no
  have eq : a.J.coe = twig a.q a.J := by
    refine le_antisymm ?_ (fun _ _ m => m.1)
    intro i j h
    exact ⟨h,by by_contra b;exact no (i,j) ⟨h,b⟩⟩
  have k := a.twigs.isAcyclic
  rw [←eq] at k
  obtain ⟨_,⟨_,p,z,_⟩,_⟩ := inner_loop cy sub
  exact k p z

end
end CoulombR3.Section3.NearAngle
