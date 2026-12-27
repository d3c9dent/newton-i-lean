import CoulombR3.Section3.ChordBoth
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

include vc panel l₀ att v cl profile bm near paid
lemma actual :
    Simulation h.toFrame B (Frame.reach B r U) (spacing U bM) (Mount.width r B U)
      e.initialScale P.t₁ n (h.bundle y) (curve h.toFrame r B U L n mode y) := by
  have phys := (l₀.realizes vc).physical_copy
  have clock : pin y.1.1 = pin (t₀ (name e)) := by
    rw [v.atSlot];exact congrArg pin (congrArg t₀ (h.label_at att))
  have low := min_scale profile (show 1 ≤ P.N by rw [phys.size];exact paid.pn)
  rw [profile.1,phys.size] at low
  obtain ⟨_,_,_,_,_,sys,_⟩ := vc.1.phys.first
  have fits : P.t₁ ≤ B.T := sys.2.2.2.1.trans_le sys.2.1
  refine ⟨fits,low,?_,?_,?_,?_⟩
  · intro i m
    have t : h.bundle y i = (project a.q t₀ i.val,z₂.1 i.val) :=
      (merge_other _ _ _ ⟨i,m⟩).trans (v.others ⟨i,m⟩)
    rw [t]
    exact Icc_subset_Icc le_rfl fits ((l₀.realizes vc).clock _)
  · exact fun i t ht => (norm_snd_le _).trans (v.bounded h i t ht)
  · intro i j a b ne t ht
    have m := (both vc panel l₀ h att v profile paid ht).1
    rcases endpoints h i j a b ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact m
    rw [norm_sub_rev];exact m
  intro i hl ht x y₀ m k ne
  have gap₁ := (cl.2 _ hl).2.2
  rw [clock] at gap₁
  have p := spaced profile bm near ht
  have q := (mul_le_mul_of_nonneg_left gap₁.le G₁.hQ.le).trans p
  rw [profile.1] at q
  have j := q.trans (mul_le_mul_of_nonneg_left (both vc panel l₀ h att v profile paid ht).2 paid.c)
  rcases endpoints h x y₀ m k ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact j
  rw [norm_sub_rev];exact j
end PhysicalPin

end
end CoulombR3.Section3.OneChord
