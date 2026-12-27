import CoulombR3.Section3.VolumePhysical
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}
variable {v : Times q} {o : Orientation q} {r : Rows q x}
    {c : Scene H} {z₀ z₁ : Phases H.verts} {a₀ : State n} {s : ℝ}
    {l : Extra q x → Cell}

variable {use : Set (Ed q)} {u : Times q → H.verts → ℝ}
    {R : Set (State n × Times q)} {f : State n × Times q → ℝ≥0∞}
    {g : Config (Ed q) → ℝ≥0∞} {ρ : Ed q → RoughPin → ℝ≥0∞} {K : ℝ≥0∞}


variable {τ : State n → ℝ}

lemma off_mid (h : Result w B A k i hn hc m q) {e : Sym2 H.verts}
    (p : e ∈ q.tree.edgeSet) : q.order.π.middle ≠ some e := by
  rw [h.choice]
  cases m with
  | plain => simp [Given]
  | specified J a l =>
    obtain ⟨_,_,_,_,_,_,_,_,_,t,_⟩ := h.info
    cases l with
    | none => simp [Given]
    | some f =>
      intro eq
      have m : embedEdge J f = e := Option.some.inj eq
      exact (t f rfl).2 (m ▸ p)

lemma book_small {I : Finset (Sym2 H.verts)} {l : List (Move H.verts)} {j t : ℕ}
    (e : w.Tiny ε) (valid : i ≤ w.g) (pn : 1 ≤ P.N)
    (sub : q.order.forest ≤ q.tree) (ac : q.tree.IsAcyclic) (edge : q.tree.Adj x y)
    (f : Book c.L c.R (rates B A (w.lo i) (w.hi i) H q.order.forest hn hc k) I j l t)
    (mem : s(x,y) ∈ covered l) (t₁ : t ≤ w.J) :
    Pins.weight B A (PinMoment.edge H hn hc s(x,y)) ≤ P.N ^ Restoration.top w := by
  obtain ⟨r,hr,v,_,mv,_,d₀,_⟩ := read_book f f mem
  cases v with
  | weak e' =>
    have eq : s(x,y) = e' := Finset.mem_singleton.mp mv
    subst e'
    have a := (slack e valid (hr.trans_le t₁)).1
    have v := (w.q (i+1)).hnu_pos
    change 0 < w.ν (i+1) at v
    have p : -w.lo i r ≤ Restoration.top w := by
      unfold Restoration.top; linarith [e.1,w.p.hnu_pos]
    exact le_trans d₀ (Real.rpow_le_rpow_of_exponent_le pn p)
  | ordinary e' r' =>
    have eq : s(x,y) = e' := Finset.mem_singleton.mp mv
    subst e'
    exact le_trans d₀.1 (Real.rpow_le_rpow_of_exponent_le pn (largest w i r))
  | group W =>
    obtain ⟨C,l,sp,_⟩ := d₀ _ mv
    exfalso
    apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ac edge)
    apply around l.loop l.mem
    intro a b t n
    exact Adj.reachable (deleteEdges_adj.mpr ⟨sub (sp _ t n),n⟩)

end
end CoulombR3.Section3.TreeVolume
