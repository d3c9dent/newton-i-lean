import NewtonI.Anchor.Mount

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
open NewtonI.Coarse (phaseAt)
open TreeVolume.Kick (cast_sub)
open NewtonI.Plain (marked_fused)

def unshear (t : ℝ) (z : PhasePoint) : PhasePoint := (z.1 - min t 0 • z.2, z.2)
lemma undo (t : ℝ) (z : PhasePoint) : unshear t (castPin t z) = z := by simp [unshear,castPin]

namespace Frame
variable (h : Frame D I)
def fast (p : RoughPin) (x : PhasePoint) : Pair :=
  (x, x + h.direct h.slot (unshear p.1 p.2))
lemma fast_m : Measurable (fun z : RoughPin × PhasePoint => h.fast z.1 z.2) := by
  unfold fast
  exact measurable_snd.prodMk (measurable_snd.add ((h.direct_m _).comp
    (show Measurable (fun z : RoughPin × PhasePoint => unshear z.1.1 z.1.2) by
      unfold unshear;fun_prop)))
end Frame

namespace Mount
variable (h : Mount a) (att : h.Attached e)

def slow := tagged a.F a.q h.slot.val

include att in
lemma oriented (y : Fin A.n → PhasePoint) :
    h.direct h.slot (y (a.turn.child h.slot.val).val-y (a.turn.father h.slot.val).val) =
    y e.r-y e.l := by
  have p := h.orient h.slot (fun j => y (code a j))
  rw [h.out_slot.1,h.out_slot.2,att.1,att.2] at p
  unfold VelocityTest.code at p
  rw [h.old_child,h.old_father] at p
  exact p
end Mount
variable {h : Mount t₁}
  (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ r₁ tm z₀) (att : h.Attached e)
  (o : Only P (subgraph t₁) e) (sc : Stable bg P)
namespace Mount
include pic att o in
lemma forest : h.slot.val.val ∈ t₁.q.order.forest.edgeSet := by
  by_contra no
  have z := Tree.lost_price (Seed.scheme t₁) pic.reg.script t₁.turn
    (show lost t₁.q h.slot.val from no)
  rw [Tree.physicalEdge,h.label_at att,Trial.label,edge_key] at z
  have d : Seed.rate bg t₁.cut < mu₀ := by
    linarith only [(rate_band bg t₁.cut).2,Spread.lam_room bg,mu_gap.2.1,lam_pos bg]
  exact (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one d).not_ge (o.heavy.trans z)

include pic att in
lemma slow_iff : h.slow ↔ P.G.fuse P.L e := by
  have d : P.L.nu = nu bg := by rw [Trial.L,pic.us.choice];rfl
  have m := mem_label t₁.span h.slot.val
  have nd := (Trial.Complete _).not_isDiag_of_mem_edgeSet (H.edgeSet_subset m)
  rw [h.label_at att] at m nd
  unfold slow tagged
  rw [pic.reg.dist,h.label_at att]
  constructor
  · intro l
    have z := marked_fused pic.us.toPrefixOK l.2
    rw [Trial.label,edge_key] at z
    exact z
  intro u
  refine ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nd,?_⟩⟩
  rw [Trial.label,edge_key,←d]
  exact u

include pic att o in
lemma untagged (j : Core t₁.q t₁.J) (no : j ≠ h.slot) : ¬tagged t₁.F t₁.q j.val := by
  intro tag
  rw [tagged,pic.reg.dist] at tag
  have z := P.G.fuse_weight P.L (P.sizes pic.us.stop) (marked_fused pic.us.toPrefixOK tag.2)
  have f : label t₁.q j.val ∈ (t₁.J.map H.hom).edgeSet := by
    rw [Subgraph.edgeSet_map]; exact ⟨_,j.2,rfl⟩
  have x := o.other _ f (h.distinct att _ no)
  have d : P.L.nu = nu bg := by rw [Trial.L,pic.us.choice];rfl
  have t : mu₁ < 1/3-5*P.L.nu := by
    rw [d]
    linarith only [nu_gap bg,mu_gap.2.1,mu_gap.2.2]
  exact (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one t).not_ge (z.trans x)

include pic att o in
lemma normal (fast : ¬h.slow) (y : PhasePoint) :
    let p := z₀.1 h.slot.val
    h.fast p y = (y,y+(P.P.z (max p.1 0) e.r-P.P.z (max p.1 0) e.l)) := by
  intro p
  have f := forest pic att o
  have d : h.slot.val.val ∉ t₁.q.order.R.edgeSet :=
    fun b => fast (pair_tagged pic.reg.script pic.us.toPrefixOK pic.reg.dist b).2.1
  have m := pic.seen.eq.kept _ f
  rw [Tree.pinData,ite_eq_right (fun z => d z.1),Tree.actual,Restore.segment] at m
  change p.2 = castPin p.1 _ at m
  rw [Frame.fast,m,undo,h.oriented att]
  rfl
end Mount

end
end NewtonI.Anchor

