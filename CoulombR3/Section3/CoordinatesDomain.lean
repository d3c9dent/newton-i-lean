import CoulombR3.Section3.CoordinatesRequest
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

variable {m : Mode H} {q : Branch H}
  {Y : Set (Sym2 H.verts)} {U₀ : Set (Sym2 (Fin n))}

def fibre (w : Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M ε d Z D A b₀ : ℝ) (k b i : ℕ) (c : Order H) (t : Pins.Times n) (r₀ : H.verts → ℝ)
    (U₀ : Set (Sym2 (Fin n))) (Y : Set (Sym2 H.verts)) (y : State n) : Set (Phases H.verts) :=
  {x | ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (m : Mode H)
    (input : Request w B A ε D Z b₀ k i hn hc m)
    (build : Compiler w B A ε D Z b₀ k n),
    history P 0 = fill y x ∧ (build input).val.order = c ∧
    Measurements w B U A M d Z k b i hn hc (build input).val t r₀ U₀ Y}

lemma fibre_ok {x : Phases H.verts} {y : State n}
    (h : x ∈ w.fibre B U M ε d Z D A b₀ k b i c t r₀ U₀ Y y) :
    let z := c.scene i t r₀ U₀ Y
    z.Legal w ∧ x ∈ w.locus B U M ε d Z D A k b z y := by
  obtain ⟨P,hn,hc,m,r,build,eq,rfl,p⟩ := h
  obtain ⟨g,h,a⟩ := check (build r).property r p
  exact ⟨g,P,hn,hc,eq,h,a⟩

theorem Regular.mono {L : Layout H.verts} {y : State n} {X X' : Set (Phases H.verts)}
    (r : Regular (H:=H) L y X) (s : X' ⊆ X) : Regular (H:=H) L y X' :=
  ⟨r.1.mono s,fun x h => r.2 x (s h)⟩

def Assertion (w : Range) (B : ExtendedBackground) (U : Pins.Calibration) (M ε d Z D A b₀ : ℝ)
    (k b n : ℕ) :=
  Nonempty (Compiler w B A ε D Z b₀ k n) ∧
  ∀ (H : Full n) (i : ℕ) (c : Order H) (t : Pins.Times n) (r₀ : H.verts → ℝ)
    (U₀ : Set (Sym2 (Fin n))) (Y : Set (Sym2 H.verts)) (y : State n),
    Regular (H:=H) (c.scene i t r₀ U₀ Y).L y (w.fibre B U M ε d Z D A b₀ k b i c t r₀ U₀ Y y)

theorem assertion (e : w.Tiny ε) (ts : w.Tests b₀ k) (hm : w.Clocks B U M)
    (s : Pins.Slots w.g w.ν d) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D ≤ 1 → ∀ b : ℕ,
    ∀ᶠ A : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, w.Assertion B U M ε d Z D A b₀ k b n := by
  filter_upwards [compiler (ε:=ε) ts hm s,uniform e hm s] with Z u j
  intro D dp du b
  filter_upwards [self_mem_nhdsWithin,j D dp du k b] with A ap h
  filter_upwards [u D dp A ap,h] with n c z
  refine ⟨c,?_⟩
  intro H i a t r U' Y y
  by_cases h : (w.fibre B U M ε d Z D A b₀ k b i a t r U' Y y).Nonempty
  · obtain ⟨x,m⟩ := h
    exact (z H _ (fibre_ok m).1 y).mono (fun _ v => (fibre_ok v).2)
  exact ⟨fun _ m => (h ⟨_,m⟩).elim,fun _ m => (h ⟨_,m⟩).elim⟩

end Range

end
end CoulombR3.Section3.Coordinates
