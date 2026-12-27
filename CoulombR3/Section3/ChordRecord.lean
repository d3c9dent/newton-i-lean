import CoulombR3.Section3.ChordActual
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

variable (tg : Tight B data.field n) (card : Fintype.card a.J.verts ≤ l)
    (source : Contact r B A n)

include num vc panel l₀ rel att u ch profile bm near paid tg source
lemma admits {w : a.J.verts × a.J.verts} (miss : loose a w) (vis : Visible h B A P w)
    (v : h.Witness B U data.field bM l P mode (record a (project a.q t₀) z₂).1 y) :
    y ∈ zone h.toFrame r B U data.field n mode (Frame.reach B r U) := by
  have l₁ : Seen B A P (code a w.1) (code a w.2) := vis.edge
  obtain ⟨t,ht,dist⟩ := source P vc.1.phys _ _ miss.ne l₁
  have m := touched paid dist (current h v w.1 ht) (current h v w.2 ht)
  exact capture h.toFrame paid panel.fld m ht miss.1.ne (fun j => miss.2 j.2)
    tg (fun clean₁ =>
      ⟨actual vc panel l₀ h att v clean₁ profile bm near paid,
        fun tri => sound num vc panel l₀ rel h att u v ch paid clean₁ tri.1 (vis.left tri),
        fun tri => sound num vc panel l₀ rel h att u v ch paid clean₁ tri.1 (vis.right tri)⟩)

omit l₀ rel ch profile bm near paid tg source in
lemma untagged (i : Core a.q a.J) (no : i ≠ h.slot) : ¬tagged a.F a.q i.val := by
  intro m
  have l₁ : label a.q i.val ∈ H.edgeSet := a.dist m
  have tm := (Finset.mem_filter.mp ((vc.2.2.1 _ l₁).mpr m)).2.2
  rw [Pins.upper,r.start] at tm
  obtain ⟨_,s⟩ := panel.lit.view.chart.restore H a.mode
  obtain ⟨w⟩ := s.window.lane P vc.1.phys 0 (Nat.zero_le _)
  rw [r.initial] at w
  have z := (w.tests.fusion (labels hn hc (label a.q i.val)) tm).2.1
  have size := (physical vc.1.phys.first).size
  rw [size,omega_weight vc.1.phys.first (by rw [size];exact panel.size) panel.pos _] at z
  have f : label a.q i.val ∈ (a.J.map H.hom).edgeSet := by
    rw [Subgraph.edgeSet_map];exact ⟨_,i.2,rfl⟩
  have x₁ := u.next _ f (h.distinct att _ no)
  have p : 1 < (n:ℝ) := by linarith [panel.size]
  have t : mu₁ < 1/3-5*r.p.nu := by linarith [nu num,mu₁_small]
  exact (Real.rpow_lt_rpow_of_exponent_lt p t).not_ge (z.trans x₁)
end PhysicalPin

end
end CoulombR3.Section3.OneChord
