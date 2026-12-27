import NewtonI.Interval.Move

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Interval
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Anchor NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {n : ℕ} {N M ζ : ℝ} {w : V}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}

open NewtonI.Seed
open FirstEquality (power)
open NewtonI.Speed (Maximal)
variable {X : Tree.Sample A.n → Trial A} {σ : Passage.Arc.Parameters} {a₁ b₁ M₁ : ℝ}
  {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₀ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {y₀ : Tree.Sample A.n}
  {b₀ : Stop.Known X (qChoice bg err h₀) σ}

open NewtonI.Coordinates
variable {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {e₀ f₀ : PairId A.n}

variable {e f : Physical.Edge A.n}
open scoped Sym2

open NewtonI.Coarse (phaseAt)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m
  area_pos area_scale rangeBox)
open NewtonI.Predict (depth)

open NewtonI.Speed (Sheet Clear)
open NewtonI.Chord (Stock)
variable {Q : Trial A} {k : ℕ} {E : Set (Tree.Sample A.n)}
 {h : Mount t₁} {j : Core t₁.q t₁.J} {ℓ : ℝ}

open NewtonI.Physical.PinLedger
variable {p : LocalTestParams} {s₁ s₂ : ℝ} {i : ℕ}
open NewtonI.Weights NewtonI.Physical.Prefix
variable (hit : Hit P bg p e s₁ s₂) (adj : e.Adj f)
  {E₀ : Set ℝ}

open CoulombR3.Section3.WindowTest (never_cross unlocked)
open CoulombR3.Section3.Coordinates.Tree
variable (rk : graphNullity (subgraph t₁).coe = 0)
  {j₀ k₀ : Core t₁.q t₁.J}
  {v₃ : TreeVolume.Times t₁.q}
  {t₃ : Pins.Times A.n}

open NewtonI.Physical.SyncPin NewtonI.Tree NewtonI.Plain
open CoulombR3.Section3.Pins (Accurate admissible variationCap Tracks restamp)
variable {pr : P.Prescribed Mp}

variable {u₃ : Pins.Times A.n}
  (st : P.Stopped)
  (low : P.G.w f ≤ P.N^P.L.lamStar)
  (small : P.G.star f ≤ P.N^(-P.L.a/2))
  (clean : ∀ j ∈ (Seed.decode t₁).paths, j ∉ t₁.J.edgeSet)
  (fl : TreeVolume.label t₁.q k₀.val = key f)
  (good : t₃ (key f) ∈ edgeSupport P f ∧ t₃ (key f) ∉ P.speedBad f)
  (same : ∀ j, j ≠ key f → t₃ j = u₃ j)
  (old : u₃ ∈ shortTimes P bg ch.B (Seed.decode t₁) pr)

lemma from_key (P : Trial A) (e : Physical.Edge A.n) : P.label (key e) = e := by
  simp only [Trial.label,edge_key]

include fl clean in
lemma off_path {j : Sym2 H.verts} (m : j ∈ (Seed.decode t₁).paths) :
    embedEdge H j ≠ key f := by
  intro e
  have b : j = k₀.val.val := embed_inj H (e.trans fl.symm)
  exact clean _ m (b.symm ▸ k₀.2)

include st low small clean fl good same old in
lemma resampled (v : (Seed.decode t₁).Valid bg P) :
    AtTime P bg H (Seed.decode t₁) t₃ ∧
      Accurate H A.T P.P.sample t₃ ch.B (clockBudget bg Mp) := by
  have a := read_time st pr v (short_subset old)
  have mem : ∀ j ∈ H.edgeSet, t₃ j ∈ edgeSupport P (P.label j) := by
    intro j m
    by_cases eq : j = key f
    · rw [eq,from_key]; exact good.1
    rw [same _ eq]; exact a.span _ m
  refine ⟨⟨mem,?_,?_,?_,?_⟩,change_one (P:=P) old.2 ?_ same⟩
  · intro j m
    by_cases eq : embedEdge H j = key f
    · unfold edgeOf
      rw [eq,from_key]
      exact Or.inr ⟨good.1,fun h => good.2 h.1,small⟩
    rw [same _ eq]; exact a.ok _ m
  · intro j m jangle
    have ne : embedEdge H j ≠ key f := by
      intro eq
      unfold edgeOf at jangle
      rw [eq,from_key] at jangle
      exact (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one
        (show P.L.lamStar < 1/3-3*P.L.chi by
          linarith only [(tiny P.L).2.1,(tiny P.L).2.2.2])).not_ge
            ((P.angle_weight_lower st jangle).trans low)
    rw [same _ ne];exact a.centre _ m jangle
  · intro j m;rw [same _ (off_path clean fl m)];exact a.path _ m
  · intro j m;rw [same _ (off_path clean fl m)];exact a.mid _ m
  exact fun j m => ⟨(a.span j m).2.trans P.P.duration,(mem j m).2.trans P.P.duration⟩

include rk st low small clean fl good same old in
lemma replaced (m : H ∈ Seed.retained P ch (subgraph t₁))
    (r : Playback P bg (Seed.decode t₁) t₁.q.order.moves) (a : t₁.F = marks P bg H)
    (w : Records P bg (Seed.decode t₁) (book t₁ m₀)) :
    Window P ch Mp t₁ m₀ (project t₁.q t₃) := by
  obtain ⟨k,d⟩ := resampled st low small clean fl good same old r.valid
  refine ⟨m,r,a,w,on_tree (Seed.frame t₁) r.valid k d.2,?_,?_,?_⟩
  · exact mem_feasible _ _ _ ((time_transfer t₁.span P.P.sample t₃).trans d.1)
  · have orig := Coarse.centered_project st t₁.span (pr:=pr) (iq:=(Seed.decode t₁).iq P)
      (fun e he => (old.1 e he).1)
    intro j hj
    have ne : TreeVolume.label t₁.q j ≠ key f := by
      intro eq
      unfold physicalEdge at hj
      rw [eq,from_key] at hj
      exact hj.not_ge (low.trans (Real.rpow_le_rpow_of_exponent_le P.one
        (by linarith only [(tiny P.L).2.1])))
    change |t₃ _ - _| ≤ _
    rw [same _ ne]
    exact orig _ hj
  intro j
  by_cases eq : TreeVolume.label t₁.q j = key f
  · have h : j.val = k₀.val.val := embed_inj H (eq.trans fl.symm)
    exact .inr (free_change rk j (h.symm ▸ k₀.2))
  left
  change t₃ _ ∉ _
  rw [same _ eq]
  exact (old.1 _ (mem_label t₁.span j)).2

end
end NewtonI.Interval
