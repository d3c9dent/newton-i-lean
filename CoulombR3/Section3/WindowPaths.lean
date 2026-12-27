import CoulombR3.Section3.WindowFar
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

include rk in
lemma empty_core : a.q.order.π.core = ∅ := by
  have z : graphNullity a.J.coe = 0 := (rank_map _ a.conn).trans rk
  have c := a.lengths.inner (z.le.trans (Nat.zero_le _))
  exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (c.trans z.le))

include rk in
lemma never_cross {x : Sym2 (Fin n)} (m : x ∈ (a.J.map H.hom).edgeSet) :
    x ∉ a.q.order.paths := by
  rintro ⟨X,u,j,y,E,cy,mem,path,f,h,ne,rfl⟩
  rw [Subgraph.edgeSet_map] at m
  obtain ⟨g,hg,e⟩ := m
  have eq : g = f := embed_inj H e
  subst g
  rcases List.mem_append.mp u with v|v
  · obtain ⟨C,w,b,l⟩ := a.lock.1 X v j y
    have k := common_spine a.sound.ac b w (fun i h n => (l i h n).1) cy path h
    exact (l f k ne).2 hg
  have x : j ∈ a.q.order.π.core :=
    Finset.mem_union_right _ (Replay.hit_covered v (show j ∈ (Replay.Move.group X).edges from y))
  simp [empty_core rk] at x

include rk in
lemma unlocked {v : H.verts} (m : v ∈ a.J.verts) :
    lock a.q.order.blank a.q.order.R a.q.order.moves v = none := by
  unfold lock
  split
  · rename_i h
    obtain ⟨g,⟨x,u⟩,w⟩ := h
    rcases List.mem_append.mp u with b|b
    · exact (a.lock.2.1 _ m _ ⟨⟨x,b⟩,w⟩).elim
    have z : x ∈ a.q.order.π.core := Finset.mem_union_right _
      (Replay.hit_covered b (by simp [Replay.Move.edges]))
    simp [empty_core rk] at z
  rfl

end
end CoulombR3.Section3.WindowTest
