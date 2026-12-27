import NewtonI.Interval.Prune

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

abbrev shortTimes (P : Trial A) (bg : Physical.Background) (B : ℝ)
    (d : PinLedger.Plan H) (pr : P.Prescribed Mp) :=
  admissible H A.T P.P.sample B (budget bg Mp)
    (pairException P (d2 bg)) (P.goodQ bg pr (d.iq P))

lemma short_meas (P : Trial A) (bg : Physical.Background) (B : ℝ)
    (d : PinLedger.Plan H) (pr : P.Prescribed Mp) :
    MeasurableSet (shortTimes P bg B d pr) :=
  Pins.admissible_meas H A.D.B.hT P.P.sample B _
    (fun e => edgeException_meas P (P.label e) _) (fun e _ => P.goodQ_meas _ pr _ e)

lemma change_one {u v : Pins.Times A.n} {B : ℝ} {k : ℕ} {b : PairId A.n}
    (a : Accurate H A.T P.P.sample u B k)
    (s : ∀ j ∈ H.edgeSet, u j ≤ A.T ∧ v j ≤ A.T)
    (eq : ∀ j, j ≠ b → v j = u j) :
    Accurate H A.T P.P.sample v B (k+1) := by
  have q := stampVariation_change_one_edge_le
    (restamp H (Pins.bins _ A.T P.P.sample) v)
    (restamp H (Pins.bins _ A.T P.P.sample) u)
    rfl b (by intro e he; simp only [restamp,eq e he])
  have z : variationCap B (k+1) = variationCap B k + 2 := by
    unfold variationCap; push_cast; ring
  unfold Accurate;rw [z]
  refine ⟨by linarith only [a.1,(abs_le.mp q).2],?_⟩
  have h := change_tracks a.2 {b} A.D.B.hT.le s
    (fun j _ m => eq j (fun e => m (Finset.mem_singleton.mpr e)))
  rw [show 4 + (variationCap B k + 2) + 200 =
    4 + variationCap B k + 200 + 2*({b} : Finset _).card by simp;ring]
  exact h

lemma short_subset {d : PinLedger.Plan H} {B : ℝ} :
    shortTimes P bg B d pr ⊆ timesOf P bg B d pr := by
  intro u a
  let z : Fin A.n := ⟨0, by exact_mod_cast (show (0:ℝ) < A.n by linarith only [P.P.sample])⟩
  refine ⟨a.1,change_one (P:=P) (b:=s(z,z)) a.2 ?_ (fun _ _ => rfl)⟩
  intro i m
  have z : u i ≤ A.T := (in_support (a.1 i m).2).2.trans P.P.duration
  exact ⟨z,z⟩

include rk in
lemma internal (j : Sym2 H.verts) (m : j ∈ t₁.J.edgeSet) : j ∈ t₁.q.tree.edgeSet := by
  have h : embedEdge H j ∈ VelocityTest.keptSet t₁ := by
    rw [WindowTest.all_kept rk]
    refine (Set.Finite.mem_toFinset _).mpr ?_
    rw [Subgraph.edgeSet_map]
    exact ⟨_,m,rfl⟩
  obtain ⟨y,hy,w⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h).1
  have eq : y = j := embed_inj H w
  exact eq ▸ mem_edgeFinset.mp hy

include rk in
lemma tree_mode : InternallyTree t₁ := fun {u v} a => internal rk s(u,v) a

include rk in
lemma free_change (j : Ed t₁.q) (m : j.val ∈ t₁.J.edgeSet) : CanRenew t₁ j := by
  have z := t₁.rank_one (show graphNullity t₁.J.coe ≤ 1 by
    rw [rank_map _ t₁.conn];exact rk.le.trans (Nat.zero_le _))
  exact ⟨tree_mode rk,m,fun a => (Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,a,m⟩⟩ : 0 < insideCost t₁.q t₁.J).ne' z⟩

end
end NewtonI.Interval

