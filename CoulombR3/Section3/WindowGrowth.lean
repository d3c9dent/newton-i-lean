import CoulombR3.Section3.WindowCharge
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

def penalty (B : ExtendedBackground) (A : ℝ) (f : LocalEdge P) :=
  max 0 (-Real.logb n (Section3.weight B A f))

lemma penalty_eq (B : ExtendedBackground) (A : ℝ) (f : LocalEdge P)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :
    negContrib n (Section3.total B A (labels hn hc)) (name f) = penalty B A f := by
  rw [negContrib,name_cost];rfl

structure Duo (r : Coordinates.Range) (B : ExtendedBackground) (A b₀ η : ℝ) (k : ℕ)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (e f : LocalEdge P) (I₀ Y : Full n) : Prop where
  grown : Grown r B A b₀ η k (labels hn hc) I₀ Y
  connected : I₀.Connected
  pair : Reduction.edges I₀ = {name e,name f}
  adj : e.Adj f
  first : name e ∈ Y.edgeSet
  next : name f ∈ Y.edgeSet
  enough : (n:ℝ)^(-(6/5):ℝ) ≤ Section3.weight B A f
  loss : Reduction.loss n (Section3.total B A (labels hn hc)) Y ≤ penalty B A f + debt r

include run pr hit in
lemma expand (m : f ∈ usable B A e) :
    ∃ I₀ Y, Duo r B A b₀ η k hn hc e f I₀ Y := by
  have pn : 1 < (n:ℝ) := by linarith [run.panel.size]
  have big := (Real.one_le_rpow pn.le (by norm_num : (0:ℝ) ≤ 3/10)).trans hit.big
  obtain ⟨v,low⟩ := Finset.mem_filter.mp m
  have adj : e.Adj f := by simpa [LocalEdge.neighbors] using v
  obtain ⟨I,c,h⟩ := local_graph e f adj
  let w := Section3.total B A (labels hn hc)
  have eq : Reduction.edges I = {name e,name f} := h
  have ne := name_ne hn hc adj
  have ne₁ : negContrib n w (name e) = 0 := le_antisymm
    (neg_le pn le_rfl (by unfold w;rw [name_cost,neg_zero,Real.rpow_zero]; exact big))
    (negContrib_nonneg ..)
  have le : Reduction.loss n w I = penalty B A f := by
    rw [Reduction.loss,eq,Finset.sum_insert (by simpa using ne),Finset.sum_singleton,ne₁,zero_add]
    exact penalty_eq _ _ _ _ _
  have seed : Reduction.Seed n w k I := by
    refine ⟨c,?_,?_,?_⟩
    · intro j m
      have mem : j ∈ Reduction.edges I := (Set.Finite.mem_toFinset _).mpr m
      rw [eq,Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with rfl|rfl <;> unfold w <;> rw [name_cost]
      · exact zero_lt_one.trans_le big
      exact (Real.rpow_pos_of_pos (zero_lt_one.trans pn) _).trans_le low
    · rw [←card_edges,eq]
      exact (Finset.card_insert_le ..).trans (by simp)
    rw [le,←penalty_eq B A f hn hc]
    exact neg_le pn (by norm_num) (by rw [name_cost];exact low)
  obtain ⟨Y,g⟩ := run.ready.grow run.panel.pos pr I seed
  have sub := SimpleGraph.Subgraph.edgeSet_mono g.done.2.2.1
  refine ⟨I,Y,g,c,eq,adj,sub ?_,sub ?_,low,g.cost (le.le.trans (le_add_of_nonneg_right r.ha.le))⟩
  all_goals
    apply (Set.Finite.mem_toFinset (Set.toFinite _)).mp
    first | change name e ∈ Reduction.edges I | change name f ∈ Reduction.edges I
    simp [eq]

end
end CoulombR3.Section3.WindowTest
