import CoulombR3.Section3.SpeedActual
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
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
  {M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open Pins.Powers
variable {w : Coordinates.Range} {i₀ j₀ : Fin n} {t₁ : ℝ}

variable {D₁ : ℝ} {f : V → Fin n}

variable {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
    {v₀ : TreeVolume.Times a.q}
variable (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (rel : p₁.RelationAt P (project a.q t₀) z₂)

variable {I₀ D : Full n} {k₀ : ℕ}
    (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (g : Grown r B A b₀ η k₀ (labels hn hc) I₀ (a.J.map H.hom))

variable (c : clear a) (ok : Scale r B A P) (hm : 0 ≤ M) (me : η ≤ M)
    (e : SmallEdges B A M hn hc (a.J.map H.hom)) (small : Fintype.card a.J.verts ≤ l)

def trajectory (p₁ : Seat a) (B : ExtendedBackground) (L : RoughSpatialField) (v : TreeVolume.Times a.q)
    (z : Phases (Ed a.q) × PhasePoint) (y : a.J.verts) (t : ℝ) :=
  atTime B L a.twigs a.entry (localPins a v z) (rootAt p₁ v) z.2 y t

include l₀ vc rel panel g c ok hm me e small
theorem smooth_comparison (y : a.J.verts) (t : ℝ) (ht : t ∈ Icc (-B.Tbar) P.t₁) :
    ‖actual P (code a y) t - trajectory p₁ B data.field (project a.q t₀) z₂ y t‖ ≤
      totalError B l (traceCap r B M n) (shift a) :=
  (pin_data l₀ vc rel c).compare (shift_nn _ panel.positive) (l₀.realizes vc).prefixes panel.fld
    (trace_cap l₀ vc panel g ok hm me e) (root_mem l₀ vc) rel.root small y t ht

theorem event_mem {u y : a.J.verts} (ne : u ≠ y) (t : ℝ) (ht : t ∈ Icc 0 P.t₁)
    (close₀ : ‖history P t (code a y) - history P t (code a u)‖ ≤ W)
    (large : gain B data.field * (W + 2*totalError B l (traceCap r B M n) (shift a)) ≤ S) :
    focus a.J (TreeVolume.pack (project a.q t₀) z₂) ∈ event p₁ B data.field (sizeR r B) S := by
  change (localPins a (project a.q t₀) z₂,z₂.2) ∈
    close B data.field a.twigs a.entry (age p₁) (sizeR r B) S
  apply close_mem ne (root_bounded l₀ vc rel panel)
  have f : age p₁ (localPins a (project a.q t₀) z₂) = rootAt p₁ (project a.q t₀) :=
    age_eq p₁ (TreeVolume.pack (project a.q t₀) z₂).1
  rw [f]
  refine (backward data.field (Kick.zero B) (to_span (l₀.realizes vc).ends ht)
    (f:=0) integrableOn_zero _ _).trans
    ((mul_le_mul_of_nonneg_left ?_ (gain_pos ..).le).trans large)
  let Y := fun i => trajectory p₁ B data.field (project a.q t₀) z₂ i t
  have h (i : a.J.verts) : ‖history P t (code a i) - Y i‖ ≤
      totalError B l (traceCap r B M n) (shift a) := by
    have d₀ := smooth_comparison l₀ vc rel panel g c ok hm me e small i t
      ⟨(Kick.zero B).1.trans ht.1,ht.2⟩
    rw [actual,cast_zero _ ht.1,pin,max_eq_left ht.1] at d₀
    exact d₀
  change ‖Y y - Y u‖ ≤ _
  have h' := h y
  rw [norm_sub_rev] at h'
  exact (norm_sub_le_norm_sub_add_norm_sub _ (history P t (code a y)) _).trans
    ((add_le_add h' ((norm_sub_le_norm_sub_add_norm_sub _ (history P t (code a u)) _).trans
      (add_le_add close₀ (h u)))).trans (by linarith))

end
end CoulombR3.Section3.VelocityTest
