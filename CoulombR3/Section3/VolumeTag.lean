import CoulombR3.Section3.VolumeEdges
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

variable (r₁ : Realizes w B U M ε d Z D A b₀ k b i q m v t₀ F₀ S₀ P)

def slowScale (N ν : ℝ) := N^(-(1/3:ℝ)+ν)
def tagged (F₀ : Set (Sym2 (Fin n))) (q : Branch H) (e : Ed q) :=
  label q e ∈ F₀

namespace Realizes
include r₁

lemma tags (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (e : Ed q) :
    tagged F₀ q e ↔ (PinMoment.edge H hn hc e.val).initialScale ≤ slowScale P.N w.p.nu := by
  have l := edges_iff.mpr (edgeSet_mono r₁.span.2.1 e.property)
  obtain ⟨_,_,_,d,_⟩ := r₁.pay
  have h : label q e ∈ H.edgeSet := embedded l
  have ne : ¬ (label q e).IsDiag := by
    obtain ⟨e,he⟩ := e
    induction e using Sym2.inductionOn with
    | _ x y =>
      have m : H.Adj x y := r₁.span.2.1 he
      simpa [label,embedEdge] using m.ne
  change label q e ∈ (scene q i v t₀ F₀ S₀).distinguished ↔ _
  rw [←d.dist _ h,Pins.actualF,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,ne,not_false_eq_true,Pins.upper,w.start]
  rfl

lemma pair_tag (j : Ed q) (pair : j.val ∈ q.order.R.edgeSet) : tagged F₀ q j := by
  obtain ⟨_,hn,hc,a,_⟩ := r₁.pay
  apply (r₁.tags hn hc j).mpr
  have pn : 1 ≤ P.N := by rw [r₁.physical_copy.size]; linarith [r₁.size]
  exact (pair_low a.pairs pair).trans (Real.rpow_le_rpow_of_exponent_le pn
    (add_le_add le_rfl ((w.mono.antitone (Nat.zero_le _)).trans_eq w.start)))

lemma distinguished (a : Charts w B U M ε d Z D A k b n) (o : Orientation q)
    (j : Ed q) (h : tagged F₀ q j) : j.val ∈ q.order.forest.edgeSet := by
  obtain ⟨C,s⟩ := a.restore H m
  obtain ⟨l⟩ := s.window.lane P r₁.prefixes 0 (Nat.zero_le _)
  rw [w.initial] at l
  obtain ⟨_,hn,hc,_⟩ := r₁.pay
  have u := (l.tests.fusion _ ((r₁.tags hn hc j).mp h)).2.1
  change _ ≤ Pins.weight B A (PinMoment.edge H hn hc j.val) at u
  rw [o.names] at u
  change _ ≤ Pins.weight B A (labels hn hc s((o.child j).val,(o.father j).val)) at u
  rw [physical_price r₁.prefixes hn hc s.ap (o.ne j)] at u
  by_contra no
  have b := u.trans (r₁.small s.tiny s.ap o j no)
  have pn : 1 < P.N := by rw [r₁.physical_copy.size]; linarith [r₁.size]
  have f : Restoration.top w < 1/3-5*w.p.nu := by
    unfold Restoration.top; linarith [w.p.hnu_lt,w.hz,w.hu']
  exact (Real.rpow_lt_rpow_of_exponent_lt pn f).not_ge b

end Realizes

end
end CoulombR3.Section3.TreeVolume
