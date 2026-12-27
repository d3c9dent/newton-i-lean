import CoulombR3.Section3.VolumeCompare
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
variable {z₂ : Phases (Ed q) × PhasePoint}

def sizeR (w : Coordinates.Range) (B : ExtendedBackground) := spanR B.toVlasovBackground w.β
def minR (w : Coordinates.Range) (B : ExtendedBackground) := infR B.toVlasovBackground w.β
def basicPin (w : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (n : ℕ) :=
  free n (minR w B) (sizeR w B) B.Tbar B.T A
def bridgePin (w : Coordinates.Range) (B : ExtendedBackground) (n : ℕ) (η : ℝ) :=
  bridge n η (sizeR w B) B.Tbar B.T
def bridgeCost (w : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (n : ℕ) (η : ℝ) :=
  ENNReal.ofReal (surcharge n η B.T B.Tbar (sizeR w B) A)

namespace Realizes
include r₁

lemma size : 3 ≤ (n:ℝ) := by
  obtain ⟨hn,_⟩ := r₁.pay.2
  exact_mod_cast hn

lemma free_edge (bound : Bounded w B A n) (r : τ (history P 0) = P.t₁)
    (o : Orientation q) (j : Ed q) :
    priceAt B A τ o j (history P 0,v) ≤
      ENNReal.ofReal (n:ℝ)⁻¹ * basicPin w B A n (v j,truth o v P j) := by
  rcases le_or_gt (v j) P.t₁ with l|l
  · have p := (r₁.range bound o j _ l).phase
    rw [r₁.actual_price r o j l, basicPin,free,← r₁.physical_copy.size]
    simp only [truth,Restoration.segment,pre_cast]
    erw [ite_eq_left p]
    apply mul_le_mul_right
    exact rate_sub _ _ r₁.ends _
  rw [r₁.late_price r o j l]; exact bot_le

lemma lost_edge (tiny : w.Tiny ε) (bound : Bounded w B A n)
    (p : TraceOK w B A n) (ap : 0 < A) (r : τ (history P 0) = P.t₁)
    (h : Related o x use v c (radius w H m) P z₂)
    (j : Ed q) (a : lost q j) :
    priceAt B A τ o j (history P 0,v) ≤
      charge q (bridgeCost w B A n (coarse w H m)) j *
      bridgePin w B n (coarse w H m) (v j,z₂.1 j) := by
  rcases le_or_gt (v j) P.t₁ with l|l
  · have s := r₁.physical_copy.size
    have pn := r₁.size
    have mark := mark_of_ranges (by rwa [s]) (r₁.range bound o j _ l)
    rw [s] at mark
    have d₀ := (top_pos w).le.trans (coarse_bounds w H m).1
    have b := (radius_small (by linarith : 1 ≤ (n:ℝ)) w H m).2
    have ne := cell_near (by unfold radius; apply boxScaleP0_pos; linarith) (h.free j a)
    have d := r₁.bridge_floor tiny bound p ap o j a l
    rw [r₁.actual_price r o j l,s,charge,ite_eq_left a,mul_assoc]
    simp only [truth,Restoration.segment,pre_cast]
    apply mul_le_mul_right
    exact mark.bridge_cost r₁.ends B.hT B.hTbar ap d₀ d b ne
  rw [r₁.late_price r o j l]; exact bot_le
end Realizes

end
end CoulombR3.Section3.TreeVolume
