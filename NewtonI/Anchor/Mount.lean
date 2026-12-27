import NewtonI.Anchor.Uniform

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : Pair} {fixed mode : Bool}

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

lemma Only.kept (u : Only P (subgraph t₁) e) (vc : Agrees P t₁) (ap : PrefixOK P ch C₀) :
    ∃ i : Core t₁.q t₁.J, label t₁.q i.val = key e := by
  have p := P.G.N_one
  have d : Seed.rate bg t₁.cut < mu₀ := by
    linarith only [(rate_band bg t₁.cut).2,Spread.lam_room bg,mu_gap.2.1,lam_pos bg]
  have l : P.N^mu₀ ≤ P.eventW (key e) := by rw [eventW,Trial.label,edge_key];exact u.heavy
  obtain ⟨j,m,h⟩ := Speed.keep_one vc ap d u.inside l
  obtain ⟨s,t⟩ := Finset.mem_inter.mp m
  have b := (Set.Finite.mem_toFinset _).mp t
  have d : j = key e := by
    by_contra eq
    exact (Real.rpow_lt_rpow_of_exponent_lt p mu_gap.2.1).not_ge (h.trans (u.other _ b eq))
  obtain ⟨j',q,rfl⟩ := Finset.mem_image.mp s
  rw [Subgraph.edgeSet_map] at b
  obtain ⟨y,hy,ey⟩ := b
  have yj : y = j' := embed_inj H ey
  exact ⟨⟨⟨_,mem_edgeFinset.mp q⟩,yj ▸ hy⟩,d⟩

structure Mount (a : Route r H) extends Frame (twig a.q a.J) (Core a.q a.J) where
  fixed : layout = actualLayout (Seat.zero a)

namespace Mount
variable (h : Mount a)
def Attached (e : Physical.Edge A.n) := code a h.left = e.l ∧ code a h.right = e.r

lemma label_at (att : h.Attached e) : label a.q h.slot.val = key e := by
  rw [←name_local (Seat.zero a),←h.fixed,h.names]
  change s(code a h.left,code a h.right) = _
  rw [att.1,att.2]; rfl

lemma old_child (j : Core a.q a.J) : (h.old j).val = a.turn.child j.val := by
  unfold Frame.old
  rw [h.fixed]
  rfl

lemma old_father (j : Core a.q a.J) : (h.before (h.old j)).val = a.turn.father j.val := by
  have t : h.old j ≠ a.entry := by
    unfold Frame.old;rw [h.fixed];exact (place a j).2
  have b := far_pos a.twigs t
  obtain ⟨i,y,z⟩ := points a _ b
  have d : i = j := (place a).injective (Subtype.ext (Subtype.ext (y.trans (h.old_child j))))
  subst i
  rw [z]
  unfold Frame.before
  rw [h.fixed]
  exact congrArg Subtype.val (first_stem b)

lemma distinct (att : h.Attached e) (j : Core a.q a.J) (no : j ≠ h.slot) :
    label a.q j.val ≠ key e := by
  rw [←h.label_at att]
  exact fun b => no (Subtype.ext (label_injective _ b))

lemma exists_attached (u : Only P (subgraph t₁) e) (vc : Agrees P t₁) (ap : PrefixOK P ch C₀) :
    ∃ h : Mount t₁, h.Attached e := by
  obtain ⟨j,y⟩ := u.kept vc ap
  rw [← name_local (Seat.zero t₁)] at y
  let h := actualLayout (Seat.zero t₁)
  obtain ⟨i,f,t⟩ : ∃ i f, h.edge j = s(i,f) :=
    ⟨_,_,rfl⟩
  change Sym2.map (code t₁) (h.edge j) = s(e.l,e.r) at y
  rw [t] at y
  change s(code t₁ i,code t₁ f) = _ at y
  rw [Sym2.eq_iff] at y
  rcases y with y|y
  · exact ⟨⟨⟨h,i,f,j,t⟩,rfl⟩,y⟩
  exact ⟨⟨⟨h,f,i,j,t.trans (Sym2.eq_swap ..)⟩,rfl⟩,y.2,y.1⟩

end Mount

end
end NewtonI.Anchor
