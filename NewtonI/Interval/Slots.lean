import NewtonI.Interval.Receipt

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

variable (root : t₁.turn.father j₀.val = t₁.ξ.val)
variable [Short B] (ctx : Near.Context X E ch Mp C₀ C a₀ B L)

open NewtonI.Anchor.Mount (breadth breadth_pos relative_bound size ordinaryCost)
open TreeVolume.Kick
open CoulombR3.Section3.WindowTest (mask joint joint_m mask_m)
open CoulombR3.Section3.Anchor.Model (smallVelocity)

open NewtonI.Coarse (fixedMass)
open NewtonI.Speed (bundle card_core)
open NewtonI.Tree.PriceData
variable (sheet : Sheet Q ch Mp C₀ a₀ t₁) (gp : Stock ch a₀ A.n A.b L)
    (sz : (subgraph t₁).edgeSet.ncard ≤ seedLimit bg)
    (un : k₀.val ∉ tags t₁) (ne : j₀ ≠ k₀)

open FirstEquality (power_plus)
variable {x₁ : ℝ}

variable (pay : Funds bg h₀ C₀ A.n A.b)
open NewtonI.Speed (exponent)

variable (el : TreeVolume.label t₁.q j₀.val = key e)
    (fl : TreeVolume.label t₁.q k₀.val = key f)
    (b : Stop.Known X (qChoice bg err h₀) σ)

variable (duo : Duo P bg e f I₀ J₀) (pair₀ : Duo P bg e f I₀ (subgraph t₁))

include rk in
lemma has_slot (m : key e ∈ (subgraph t₁).edgeSet) :
    ∃ j : Core t₁.q t₁.J, TreeVolume.label t₁.q j.val = key e := by
  change key e ∈ (t₁.J.map H.hom).edgeSet at m
  rw [Subgraph.edgeSet_map] at m
  obtain ⟨j,mem,eq⟩ := m
  exact ⟨⟨⟨j,internal rk j mem⟩,mem⟩,eq⟩

include hit adj fl in
lemma cheap (ap : Agrees P t₁) (u : PrefixOK P ch C₀) :
    k₀.val ∉ tags t₁ := by
  intro m
  have b : TreeVolume.label t₁.q k₀.val ∈ t₁.F := m.2.1
  rw [ap.2.2,fl] at b
  have x := Near.scale_marked u b.2
  rw [Near.price_key] at x
  exact (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one
    ((show lamStar bg < mu₀ by unfold lamStar; linarith only [Spread.lam_room bg,Anchor.mu_gap.2.1,lam_pos bg]).trans (Near.scale_gt bg))).not_ge
      (x.trans (hit.low f adj))

open NewtonI.Speed (Marker)
abbrev TreeCode (bg : Background) := Fin (Speed.bins bg) × Marker bg × Marker bg

abbrev TreeSlot (t : Pass bg h₀ H) :=
  {s : Physical.Edge A.n × Fin (Speed.bins bg) × Core t.q t.J × Core t.q t.J //
    graphNullity (subgraph t).coe = 0 ∧
    (subgraph t).edgeSet.ncard ≤ seedLimit bg ∧
    TreeVolume.label t.q s.2.2.1.val = key s.1 ∧
    t.turn.father s.2.2.1.val = t.ξ.val ∧
    s.2.2.2.val ∉ tags t ∧ s.2.2.1 ≠ s.2.2.2}

def number (sz : (subgraph t₁).edgeSet.ncard ≤ seedLimit bg) (j : Core t₁.q t₁.J) :
    Marker bg := ⟨(Fintype.equivFin _ j).val,(Fintype.equivFin _ j).isLt.trans_le (card_core sz)⟩

lemma number_inj (sz : (subgraph t₁).edgeSet.ncard ≤ seedLimit bg) :
    Injective (number sz) :=
  fun _ _ h => (Fintype.equivFin _).injective (Fin.ext (congrArg (fun i : Marker bg => i.val) h))

def index (s : TreeSlot t₁) : TreeCode bg := (s.1.2.1,number s.2.2.1 s.1.2.2.1,number s.2.2.1 s.1.2.2.2)

lemma index_inj : Injective (index (t₁:=t₁)) := by
  rintro ⟨⟨e,i,j,l⟩,rk,sz,el,root,un,ne⟩ ⟨⟨f,i',j',l'⟩,rk',sz',el',root',un',ne'⟩ h
  simp only [index,Prod.mk.injEq] at h
  obtain ⟨rfl,h₁,h₂⟩ := h
  obtain rfl := number_inj sz h₁
  obtain rfl := number_inj sz h₂
  obtain rfl := key_injective (el.symm.trans el')
  rfl

def treeRow (b : Stop.Known X (qChoice bg err h₀) σ) (p : LocalTestParams)
    (t : Pass bg h₀ H) (u : TreeCode bg) : Bid A t.q :=
  if h : ∃ s : TreeSlot t, index s = u then
    treeBid b p h.choose.1.1 h.choose.1.2.2.1 h.choose.1.2.2.2 (Speed.exponent bg h.choose.1.2.1)
  else Near.dead X t

lemma treeRow_eq (p : LocalTestParams) (s : TreeSlot t₁) :
    treeRow b p t₁ (index s) = treeBid b p s.1.1 s.1.2.2.1 s.1.2.2.2 (Speed.exponent bg s.1.2.1) := by
  have h : ∃ u : TreeSlot t₁, index u = index s := ⟨s,rfl⟩
  rw [treeRow,dite_eq_left h,index_inj h.choose_spec]

include ctx pay in
lemma treeRow_ok (lp : Listed bg p) (t : Pass bg h₀ H) (u : TreeCode bg) (d : Badge A t) :
    Budgeted X ch Mp C₀ C a₀ t d (treeRow b p t u) := by
  unfold treeRow
  split
  next h =>
    let s := h.choose
    exact .inr (tree_priced s.2.1 s.2.2.2.2.1 ctx s.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 pay s.2.2.2.1 b lp _)
  exact .inl (Near.dead_priced ctx.venue ctx.equip.fine)


end
end NewtonI.Interval

