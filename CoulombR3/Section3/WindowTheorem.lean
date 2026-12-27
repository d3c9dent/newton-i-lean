import CoulombR3.Section3.WindowRare
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.WindowTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord NearAngle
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
  {tree : G.IsTree} {o v y : V} {ν : V → Measure RoughPin}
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

variable {e f : LocalEdge P} {F₁ : PulseProfile P e.left e.right}
  {h : Mount a} {Y : Full n} {l' : ℕ} {s' t' Q D₂ : ℝ}

open PrefixMass
variable {p : LocalTestParams} (tr : Stop.Track B A P) {s₁ s₂ : ℝ}
variable (hit : Hit B U p A s₁ s₂ e F₁) {E₀ : Set ℝ}
variable (duo : Duo r B A b₀ η k hn hc e f I₀ Y)
    (pair : Duo r B A b₀ η k hn hc e f I₀ (a.J.map H.hom))
    (rk : graphNullity (a.J.map H.hom).coe = 0)
    (ii : i ≤ r.g+1)

variable {u₁ u₂ : Core a.q a.J}
    (el : label a.q u₁.val = name e) (fl' : label a.q u₂.val = name f)
    (root : a.ξ.val.val = e.left)
    (tab : Pins.Timetable P B U r.base A d bM)
    {req : Pins.Request n} (legal : a.Legal B U A k b hn hc req)
    (given : name e ∈ req.prescribed)
    (elig : t₀ ∈ a.useTimes B U A d bM Z k b hn hc req)
variable (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (rel : p₁.RelationAt P (project a.q t₀) z₂)
    (level : e.initialScale ≤ Q)

variable (slim : r.p.lamStar < mu₁/10^6) (tiny : 100*θ ≤ r.base.nu) (step₀ : d ≤ r.base.nu)

def family {ι : Type} (X : ι → Mark) (S : Finset ι) : Mark :=
  fun {_} {_} hn hc => ∃ i ∈ S, X i hn hc

lemma rare_family {ι : Type} {X : ι → Mark} {S : Finset ι}
    (some₁ : S.Nonempty)
    (pay : ∀ i ∈ S, Stop.Rare r B A D₀ Z M₀ (X i)) :
    Stop.Rare r B A D₀ Z M₀ (family X S) := by
  obtain ⟨u,m⟩ := some₁
  have base := pay u m
  clear m
  induction S using Finset.induction_on with
  | empty =>
    refine rare_mono base ?_
    filter_upwards with n P hn hc _ z
    obtain ⟨i,h,_⟩ := z
    exact (Finset.notMem_empty _ h).elim
  | @insert j t no ih =>
    refine rare_split (pay _ (Finset.mem_insert_self ..)) (ih (fun i h => pay i
      (Finset.mem_insert_of_mem h))) ?_
    filter_upwards with n P hn hc _ z
    obtain ⟨i,h,p⟩ := z
    rcases Finset.mem_insert.mp h with rfl|v
    · exact .inl p
    exact .inr ⟨i,v,p⟩

def intervals (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) : Mark :=
  family (testAt r B A) (Finset.range (r.g+2))

include num et pb cl fk seq slim tiny step₀
/-- §3.18, p:interval. All windows in the finite list, with no restriction on
the number of additional chords of the selected graph. -/
theorem proposition_3_24_interval :
    Stop.Rare r B A D₀ Z M₀ (intervals r B A) := by
  refine rare_family (Finset.nonempty_range_iff.mpr (by omega)) ?_
  intro j h
  exact rare_at num et pb cl fk seq (by have := Finset.mem_range.mp h;omega) slim tiny step₀

theorem local_tests :
    Stop.Rare r B A D₀ Z M₀ (fun {_} {P} _ _ => Stop.localHit r B A P P.t₁) := by
  refine rare_split (VelocityTest.pairs num.toLocalNumbers fk seq)
    (proposition_3_24_interval num et pb cl fk seq slim tiny step₀) ?_
  filter_upwards with n P hn hc _ h
  obtain ⟨i,w,q|q⟩ := h
  · exact .inl q
  exact .inr ⟨i,w,q⟩

end
end CoulombR3.Section3.WindowTest
