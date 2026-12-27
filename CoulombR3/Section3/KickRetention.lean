import CoulombR3.Section3.KickMatching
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
    {c : Scene H} {lit₀ lit₁ : Phases H.verts} {a₀ : State n} {s : ℝ}
    {l : Extra q x → Cell}

variable {use : Set (Ed q)} {u : Times q → H.verts → ℝ}
    {R : Set (State n × Times q)} {f : State n × Times q → ℝ≥0∞}
    {g : Config (Ed q) → ℝ≥0∞} {ρ : Ed q → RoughPin → ℝ≥0∞} {K : ℝ≥0∞}


variable {τ : State n → ℝ}

variable (r₁ : Realizes w B U M ε d Z D A b₀ k b i q m v t₀ F₀ S₀ P)

open Kick
variable {lit₂ : Phases (Ed q) × PhasePoint} {j₀ i₀ : Fin n}

structure Light (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M ε d Z D A C : ℝ) (k b n : ℕ) : Prop where
  view : Survey w B U M ε d Z D A k b n
  gate : Sized B U M A n
  emit : Emit w B U M A C n

lemma d_heavy {l : LocalTestParams} (e : LocalEdge P) (g : Sized B U M A P.N)
    (ap : 0 < A) (L : Lane P B U l A d M) (h : large B A e) :
    P.N^(-l.a/2) < (e.dStar B.Tbar).real univ := by
  have pn : 1 ≤ P.N := by linarith [g.big]
  obtain ⟨_,F,y⟩ := centred L pn h
  exact lt_of_le_of_lt (Real.rpow_le_one_of_one_le_of_nonpos pn (by linarith [l.a_pos]))
    (sized_profile g ap L.table.maxTime y h).1

namespace Realizes
variable (lit : Light w B U M ε d Z D A C k b n)
include r₁ lit

lemma retains (e : Sym2 H.verts) (h : e ∈ H.coe.edgeSet)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (big : large B A (PinMoment.edge H hn hc e)) :
    e ∈ q.order.forest.edgeSet := by
  by_contra no
  obtain ⟨leg,_,_,t,a⟩ := r₁.pay
  obtain ⟨_,s⟩ := lit.view.chart.restore H m
  have pn : 1 ≤ P.N := by rw [r₁.physical_copy.size]; linarith [r₁.size]
  have len := leg.erased.len
  have j := deleted_bill (c:=scene q i v t₀ F₀ S₀) (j₁:=e) h no
  rcases Finset.mem_union.mp j with l|l
  · exact not_group (c:=scene q i v t₀ F₀ S₀) r₁.prefixes s.tiny t.valid pn a.outer l
      ((Nat.le_add_right ..).trans len) big
  rcases Finset.mem_union.mp l with p|p
  · obtain ⟨L⟩ := s.window.lane P r₁.prefixes i t.valid
    have g : Sized B U M A P.N := by rw [r₁.physical_copy.size]; exact lit.gate
    exact (d_heavy _ g s.ap L big).not_ge (t.chosenD e (by simpa using p))
  exact not_group (c:=scene q i v t₀ F₀ S₀) r₁.prefixes s.tiny t.valid pn a.inner p len big

lemma contains (x : H.verts) (ne : x.val ≠ j₀) (big : hard B A P x j₀) :
    ∃ y : H.verts, y.val = j₀ ∧ q.order.forest.Adj x y := by
  obtain ⟨_,hn,hc,t,_⟩ := r₁.pay
  obtain ⟨_,s⟩ := lit.view.chart.restore H m
  have g := s.edge hn hc r₁.prefixes t.chosen x x.property j₀ ne
  have a : H.Adj x j₀ := by
    apply in_row.mp
    by_contra h
    have m := g h
    rw [←r₁.physical_copy.size] at m
    have pn : 1 ≤ P.N := by rw [r₁.physical_copy.size]; linarith [r₁.size]
    exact (show P.N^(7/10:ℝ) < _ from big).not_ge (m.trans
      (Real.rpow_le_rpow_of_exponent_le pn (by linarith [s.tiny.cap])))
  let y : H.verts := ⟨j₀,a.snd_mem⟩
  exact ⟨y,rfl,r₁.retains lit s(x,y) a hn hc ((convert_large r₁.prefixes hn hc s.ap ne).mpr big)⟩

lemma untagged (o : Orientation q) (j : Ed q)
    (h : hard B A P (o.child j) (o.father j)) : ¬ tagged F₀ q j := by
  obtain ⟨_,s⟩ := lit.view.chart.restore H m
  obtain ⟨L⟩ := s.window.lane P r₁.prefixes 0 (Nat.zero_le _)
  rw [w.initial] at L
  obtain ⟨_,hn,hc,_⟩ := r₁.pay
  intro a
  have u := (L.tests.fusion _ ((r₁.tags hn hc j).mp a)).2.2.1
  change Pins.weight B A (PinMoment.edge H hn hc j.val) ≤ _ at u
  rw [o.names] at u
  change Pins.weight B A (labels hn hc s((o.child j).val,(o.father j).val)) ≤ _ at u
  rw [physical_price r₁.prefixes hn hc s.ap (o.ne j)] at u
  have pn : 1 ≤ P.N := by rw [r₁.physical_copy.size]; linarith [r₁.size]
  exact (show P.N^(7/10:ℝ) < _ from h).not_ge
    (u.trans (Real.rpow_le_rpow_of_exponent_le pn (by linarith [w.p.hnu_lt,w.hz,w.hu'])))
end Realizes

end
end CoulombR3.Section3.TreeVolume
