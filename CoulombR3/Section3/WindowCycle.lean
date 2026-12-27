import CoulombR3.Section3.WindowQuick
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.WindowTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord NearAngle
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o v y : V} {ν : V → Measure RoughPin}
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

open PrefixMass
variable {p : LocalTestParams} (tr : Stop.Track B A P) {s₁ s₂ : ℝ}
variable (hit : Hit B U p A s₁ s₂ e F₁) {E₀ : Set ℝ}
variable (duo : Duo r B A b₀ η k hn hc e f I₀ Y)
    (pair : Duo r B A b₀ η k hn hc e f I₀ (a.J.map H.hom))
    (rk : graphNullity (a.J.map H.hom).coe = 0)
    (ii : i ≤ r.g+1)

variable {u₁ u₂ : Core a.q a.J}
    (el : label a.q u₁.val = name e) (fl' : label a.q u₂.val = name f)
    (root : a.ξ.val.val = e.left)
    (tab : Pins.Timetable P B U r.base A d bM)
    {req : Pins.Request n} (legal : a.Legal B U A k b hn hc req)
    (given : name e ∈ req.prescribed)
    (elig : t₀ ∈ a.useTimes B U A d bM Z k b hn hc req)
variable (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (rel : p₁.RelationAt P (project a.q t₀) z₂)
    (level : e.initialScale ≤ Q)

variable (cyc : graphNullity (a.J.map H.hom).coe ≠ 0)
    (dark : ¬ Two (a.J.map H.hom) (Section3.total B A (labels hn hc)) ((n:ℝ)^mu₁))
    {w₁ : a.J.verts × a.J.verts} (miss : loose a w₁)

def Ring (J : H.coe.Subgraph) (e₀ : Sym2 (Fin n)) :=
  ∃ j ∈ cyclic J.coe, onEdges J j = e₀

include cyc in
lemma loose_exists : ∃ w, loose a w := by
  by_contra! no
  have eq : a.J.coe = twig a.q a.J := by
    refine le_antisymm ?_ (fun _ _ m => m.1)
    intro i j h
    exact ⟨h,by by_contra b;exact no (i,j) ⟨h,b⟩⟩
  apply cyc
  rw [←rank_map _ a.conn,eq,graphNullity,a.twigs.isAcyclic.ncard_edgeSet_add_card_connectedComponent,
    Nat.sub_self]

include miss in
lemma loose_cycle :
    Ring a.J s(VelocityTest.code a w₁.1,VelocityTest.code a w₁.2) := by
  refine ⟨s(w₁.1,w₁.2),Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr miss.1,?_⟩,rfl⟩
  intro m
  refine isBridge_iff.mp m ((a.twigs.connected _ _).mono ?_)
  intro x y h
  refine deleteEdges_adj.mpr ⟨h.1,?_⟩
  intro u
  have eq : s(x,y) = s(w₁.1,w₁.2) := u
  have t : (twig a.q a.J).Adj w₁.1 w₁.2 :=
    (show s(w₁.1,w₁.2) ∈ (twig a.q a.J).edgeSet by rw [←eq];exact h)
  exact miss.2 t.2

lemma triangle_cycle {x y : a.J.verts} (adj : a.J.coe.Adj x y)
    (tri : Pivot.Triangle h.toFrame x y) :
    Ring a.J (label a.q (h.idx x).val) := by
  have d₀ := h.layout.edge_mem (h.idx x)
  rw [←h.out_line,h.out_idx tri.1.1] at d₀
  have b : a.J.coe.Adj x (h.pred x) := (show (twig a.q a.J).Adj x _ from d₀).1
  have c : a.J.coe.Adj y (h.pred x) := by
    have u := h.layout.edge_mem h.slot
    rw [h.names] at u
    have v : a.J.coe.Adj h.left h.right := (show (twig a.q a.J).Adj _ _ from u).1
    rcases PhysicalPin.endpoints h _ _ tri.2.2.1 tri.2.1 tri.2.2.2 with z|z
    · rw [z.1,z.2];exact v.symm
    rw [z.1,z.2];exact v
  refine ⟨s(x,h.pred x),Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr b,?_⟩,?_⟩
  · have s : (a.J.coe.deleteEdges {s(x,h.pred x)}).Adj x y :=
      deleteEdges_adj.mpr ⟨adj,by simp [b.ne,c.ne]⟩
    have t : (a.J.coe.deleteEdges {s(x,h.pred x)}).Adj y (h.pred x) :=
      deleteEdges_adj.mpr ⟨c,by simp [adj.ne.symm,c.ne]⟩
    exact fun m => isBridge_iff.mp m (s.reachable.trans t.reachable)
  rw [←name_local (Seat.zero a),←h.fixed,←h.out_line,h.out_idx tri.1.1];rfl

end
end CoulombR3.Section3.WindowTest
