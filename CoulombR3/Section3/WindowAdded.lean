import CoulombR3.Section3.WindowGrowth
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

lemma fresh {I J : G.Subgraph} {g : ℕ} (pn : 1 ≤ N) (et : 0 < η)
    (al : 0 < A) (con : I.Connected)
    (s : Relation.ReflTransGen (Reduction.Move N η A b₀ w g k) I J) :
    ∀ e ∈ J.edgeSet, e ∉ I.edgeSet →
      N^(-(4*A)) ≤ w e ∧ (Reduction.d J = 0 → 1 ≤ w e) := by
  induction s with
  | refl => exact fun _ m h => False.elim (h m)
  | @tail J K s a ih =>
    obtain ⟨c,_,_⟩ := rising con s
    rcases a with ⟨u,m,v,e,_,he,rfl⟩|h
    · have j := d_mono (touch_conn29 _ c m e) c le_sup_left
      rw [touch_edges29]
      intro i hi no
      rcases hi with rfl|hi
      · have high := (Real.one_le_rpow pn et.le).trans_lt he
        exact ⟨(Real.rpow_le_one_of_one_le_of_nonpos pn (by linarith)).trans high.le,
          fun _ => high.le⟩
      obtain ⟨a,b⟩ := ih i hi no
      exact ⟨a,fun t => b (Nat.eq_zero_of_le_zero (j.trans t.le))⟩
    intro i hi no
    have z := h.2.2.1
    refine ⟨?_,fun eq => by omega⟩
    by_cases y : i ∈ J.edgeSet
    · exact (ih i y no).1
    exact h.2.2.2.2.1 i (by simp [Reduction.edges,hi,y])

variable (duo : Duo r B A b₀ η k hn hc e f I₀ Y)
include duo et in
lemma fresh_pair (x : Sym2 (Fin n)) (m : x ∈ Y.edgeSet) (e' : x ≠ name e) (f' : x ≠ name f) :
    (n:ℝ)^(-(4*r.α)) ≤ Section3.total B A (labels hn hc) x ∧
    (graphNullity Y.coe = 0 → 1 ≤ Section3.total B A (labels hn hc) x) := by
  have np : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have no : x ∉ I₀.edgeSet := by
    intro h
    have z : x ∈ Reduction.edges I₀ := (Set.Finite.mem_toFinset _).mpr h
    simp [duo.pair,e',f'] at z
  obtain ⟨a,b⟩ := fresh np et r.ha duo.connected duo.grown.done.1 x m no
  rw [rank_formula duo.grown.done.2.2.2.1]
  exact ⟨a,b⟩

end
end CoulombR3.Section3.WindowTest
