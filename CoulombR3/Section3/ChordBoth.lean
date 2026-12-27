import CoulombR3.Section3.ChordPoint
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.OneChord
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor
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
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

variable {I₀ D₀' : Full n} {e f : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {x : Pair} {mode : Bool} {j₀ j₁ : Core a.q a.J}
variable (num : Numbers r θ η) (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (g : Grown r B A b₀ η k (labels hn hc) I₀ (a.J.map H.hom))
    (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : (Seat.zero a).Lives B U bM d Z A k b hn hc t₀)
    (rel : (Seat.zero a).RelationAt P (project a.q t₀) z₂)

open Pivot
namespace PhysicalPin
variable (h : Mount a) (att : h.Attached e)
    (u : Only B A hn hc (a.J.map H.hom) e)

variable {y : Input h.slot} {test : Input h.slot → ℝ≥0∞} {mt : Measurable test}

variable (v : h.Witness B U L bM l P mode (record a (project a.q t₀) z₂).1 y)


variable (lit : Illuminated a B A P) (ch : Checked B A d P a.q (project a.q t₀))
    {C₁ H₁ : ℝ} (f₁ : Rates B W C₁ H₁ n) (cl : Clear h.toFrame (gap n) (floorV n) y)

variable (profile : U.fits e G₁) (bm : 0 ≤ bM) (near : |pin (t₀ (name e))-G₁.tau| ≤ bM*G₁.h)
    (paid : Rates B (Frame.reach B r U) (spacing U bM) (Mount.width r B U) n)

include v in
lemma current (i : a.J.verts) (ht : t ∈ Icc 0 P.t₁) :
    ‖curve h.toFrame r B U L n mode y i t - history P t (code a i)‖ ≤ secondary n := by
  have x₁ := (v.close h i t ⟨by linarith [ht.1,B.hTbar],ht.2⟩).trans v.acc.small.le
  rw [Mount.actual_now _ _ ht.1] at x₁
  exact x₁

lemma endpoints (i j : a.J.verts) (m : ¬h.free i) (k : ¬h.free j) (ne : i ≠ j) :
    (i = h.left ∧ j = h.right) ∨ (i = h.right ∧ j = h.left) := by
  unfold Frame.free at m k
  push Not at m k
  by_cases u : i = h.left
  · exact .inl ⟨u,k (fun v => ne (u.trans v.symm))⟩
  exact .inr ⟨m u,by by_contra v;exact ne ((m u).trans (k v).symm)⟩

include vc panel l₀ att v paid profile in
lemma both (ht : t ∈ Icc 0 P.t₁) :
    let Z := fun i => curve h.toFrame r B U L n mode y i t
    ‖(Z h.left).2-(Z h.right).2‖ ≤ Mount.width r B U*e.initialScale+2*thin n ∧
      ‖sep (recorded P e.left e.right t)‖ ≤ ‖(Z h.left).1-(Z h.right).1‖ + 2*thin n := by
  intro Z
  have a₁ : ‖Z h.left - history P t e.left‖ ≤ thin n := by
    rw [←att.1];exact (current h v _ ht).trans paid.sec_le
  have a₂ : ‖history P t e.right - Z h.right‖ ≤ thin n := by
    rw [norm_sub_rev,←att.2];exact (current h v _ ht).trans paid.sec_le
  have p := h.relative_bound vc panel l₀ att profile ht
  rw [norm_sub_rev] at p
  constructor
  · have d := (norm_snd_le (history P t e.left-history P t e.right)).trans p
    have c := move_cost ((norm_snd_le (Z h.left - history P t e.left)).trans a₁)
      ((norm_snd_le (history P t e.right - Z h.right)).trans a₂)
    simp only [Prod.snd_sub] at c d
    linarith only [c,d]
  rw [norm_sub_rev] at a₁ a₂
  have c := move_cost ((norm_fst_le (history P t e.left - Z h.left)).trans a₁)
    ((norm_fst_le (Z h.right - history P t e.right)).trans a₂)
  exact c.trans (by linarith)
end PhysicalPin

end
end CoulombR3.Section3.OneChord
