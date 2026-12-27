import CoulombR3.Section3.VolumeLost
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

include r₁

lemma Realizes.small (tiny : w.Tiny ε) (ap : 0 < A) (o : Orientation q) (j : Ed q)
    (h : lost q j) :
    bulkWeight P B.T A (o.child j) (o.father j) ≤ P.N ^ Restoration.top w := by
  let c := scene q i v t₀ F₀ S₀
  obtain ⟨leg,hn,hc,d₁,a⟩ := r₁.pay
  have hr : Result w B A k i hn hc m q := by
    obtain ⟨_,_,_,_,_,q,_⟩ := r₁
    exact q
  have p : 1 ≤ P.N := by
    rw [r₁.physical_copy.size]; exact_mod_cast (by omega : 1 ≤ n)
  have t : q.tree.Adj (o.child j) (o.father j) := by
    have m := j.property; rwa [o.names] at m
  have no : ¬ c.forest.Adj (o.child j) (o.father j) := by
    unfold lost at h; rwa [o.names] at h
  have z := deleted_bill (c:=c) (j₁:=s(o.child j,o.father j)) (r₁.span.2.1 t) no
  rw [←physical_price r₁.prefixes hn hc ap (o.ne j)]
  have l := leg.erased.len
  rcases Finset.mem_union.mp z with a₁|x
  · exact book_small (c:=c) tiny d₁.valid p r₁.span.1 r₁.span.2.2.isAcyclic t a.outer a₁
      ((Nat.le_add_right ..).trans l)
  rcases Finset.mem_union.mp x with a₂|a₂
  · exact (off_mid (e:=s(o.child j,o.father j)) hr t (by simp at a₂; exact a₂)).elim
  exact book_small (c:=c) tiny d₁.valid p r₁.span.1 r₁.span.2.2.isAcyclic t a.inner a₂ l

lemma Realizes.range (bound : Bounded w B A n) (o : Orientation q)
    (j : Ed q) (s : ℝ) (u : s ≤ P.t₁) :
    Ranges P B.toVlasovBackground A w.β (o.child j) (o.father j) (pin s) :=
  bound P r₁.prefixes _ _ (o.ne j) _ ⟨le_max_right ..,max_le u r₁.physical_copy.nn⟩

end
end CoulombR3.Section3.TreeVolume
