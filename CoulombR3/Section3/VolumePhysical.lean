import CoulombR3.Section3.VolumeInvest
import CoulombR3.Section3.VolumePair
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

def Bounded (w : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (n : ℕ) :=
  ∀ P : GroupSystem n, w.Prefixes B A P →
    ∀ i j : Fin n, i ≠ j → ∀ t ∈ Icc 0 P.t₁, Ranges P B.toVlasovBackground A w.β i j t

theorem bounded (w : Coordinates.Range) (B : ExtendedBackground) (ap : 0 < A) :
    ∀ᶠ n : ℕ in atTop, Bounded w B A n := by
  obtain ⟨_,_,_,_,N,h⟩ := proposition_bulk_proof B.toVlasovBackground w.β w.γ
    w.hβ w.hβγ w.hγ w.C w.hC A ap w.c w.hc
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 3] with n hn h₃ P p i j l t s
  obtain ⟨Ω,inst,S,x,u,g,a,b,c,d,e,_⟩ := p.first
  exact embed_pair g h₃ ap (h n hn S x u P g a b c d e).2.1 l s

lemma Orientation.ne (o : Orientation q) (e : Ed q) :
    (o.child e).val ≠ (o.father e).val := by
  have x := e.property
  rw [o.names] at x
  exact fun h => (show q.tree.Adj _ _ from x).ne (Subtype.ext h)

namespace Realizes

variable (r₁ : Realizes w B U M ε d Z D A b₀ k b i q m v t₀ F₀ S₀ P)

include r₁

lemma prefixes : w.Prefixes B A P := by
  obtain ⟨_,_,_,_,h,_⟩ := r₁
  exact h.phys

lemma ends : P.t₁ ≤ B.T := (prefix_info r₁.prefixes.first).2.2.2

lemma runs (t : ℝ) (h : t ≤ P.t₁) :
    motion (history P 0,t) = history P (max t 0) :=
  motion_true r₁.physical_copy (r₁.ends.trans B.hT_le_one) t h

lemma actual_price (e : τ (history P 0) = P.t₁) (o : Orientation q) (j : Ed q)
    (h : v j ≤ P.t₁) :
    priceAt B A τ o j (history P 0,v) =
      ENNReal.ofReal P.N⁻¹ * rate P.N B.Tbar (blockLen B.T P.N) A P.t₁
        (pre (v j,truth o v P j)) := by
  simp only [priceAt,density,e,samplePin,r₁.runs _ h,truth,Restoration.segment,
    pre_cast,r₁.physical_copy.size]
  rfl

lemma late_price (e : τ (history P 0) = P.t₁) (o : Orientation q) (j : Ed q)
    (h : P.t₁ < v j) : priceAt B A τ o j (history P 0,v) = 0 := by
  have s := r₁.physical_copy.nn.trans_lt h
  simp [priceAt,density,e,samplePin,rate,mem_Icc,mem_Ioc,not_le.mpr s,not_le.mpr h]

end Realizes

end
end CoulombR3.Section3.TreeVolume
