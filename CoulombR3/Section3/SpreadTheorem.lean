import CoulombR3.Section3.SpreadAdmit
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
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
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {D₁ : Full n} {j₁ : ℕ}

variable (num : Numbers r θ η) (ix : Indices r b₀ θ k i j) (et : 0 < η)
    (occ : Occurrence r B A b₀ η (r.lo i j) (r.hi i j) k hn hc I₀ D₁ S₀)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pb : lim r.g k η ≤ b) (pr : FirstEquality.Prepared r B A D₀ Z M₀ hn hc)
    (pres : Pressure U P B A) (lic : Licensed r U P B A)
    (sample : Sample n (minR r B) (sizeR r B) B.T B.Tbar A)
    (bd : TreeVolume.Bounded r B A n) (ok : Scale r B A P)
    (fl : trials r ≤ (n:ℝ)^θ)
    (en : allFees r B data.field A (trials r) (VelocityTest.limit r k η) n ≤ power n θ)

variable (cl : r.Clocks B U bM) (fk : K ≠ ⊤)
    (seq : ∀ᶠ n : ℕ in atTop, Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)

lemma trials_small (r : Coordinates.Range) (hp : 0 < θ) :
    ∀ᶠ n : ℕ in atTop, trials r ≤ (n:ℝ)^θ :=
  ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop _)

include num ix et pb cl fk seq in
/-- §3.15, p:twolarge. The physical triggering loop can be any witness and
    the enlargement can be any admissible stopped growth of its seed. -/
theorem proposition_3_19_twolarge :
    Stop.Rare r B A D₀ Z M₀ (large r B A b₀ η k i j) := by
  obtain ⟨_,run⟩ := seq.exists
  have ap := run.panel.pos
  refine probability_bound fk run.ready.room (zero_le_one' ℝ) ?_ (seq.mono (fun _ t => t.ready))
  filter_upwards [seq,grid_count num.pos,scales r B ap,pressure r B U ap, license cl ap,
    sampled (boundsR B.toVlasovBackground r.β).2 (size_one r B) B.hTbar B.hT ap,
    TreeVolume.bounded r B ap,trials_small r num.pos,
    allFees_small r B data.field (trials r) (VelocityTest.limit r k η) ap θ num.pos]
    with n run j₀ sc pres lic sample bd fl en _
  exact file_covers (request r B data.field A η θ k i j n) j₀ (fun pr hit =>
    admit num ix et run pb pr (pres _ pr.pref) (lic _ pr.pref) sample bd (sc _ pr.pref) fl en hit)

end
end CoulombR3.Section3.Spread
