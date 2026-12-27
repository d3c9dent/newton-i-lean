import NewtonI.Spread.Extract
import NewtonI.Spread.Windows
import NewtonI.Seed.Playback

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}


open NewtonI.Seed NewtonI.Coordinates
variable {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {e₀ : PairId A.n}
  {t₁ : Pass bg h₀ H} {a₁ b₁ : ℝ}

def removed (a : Route r H) := a.cut.map (onEdges a.J)

def weak (P : Trial A) (e : PairId A.n) :=
  ¬ P.G.isolated P.L (P.label e) ∧ P.G.star (P.label e) ≤ P.N^(-P.L.a/2)

def selectCut (P : Trial A) (e : PairId A.n) :=
  if weak P e then some e else none

lemma lift_cut (s : P.Stopped) (cy : loopSet ⊤ S₀)
    (sub : (↑S₀ : Set _) ⊆ (J.map H.hom).edgeSet) (m : e₀ ∈ S₀) :
    ∃ cut : Option (Sym2 J.verts), CutOK P J cut ∧
    cut.map (onEdges J) = selectCut P e₀ := by
  obtain ⟨E,c,rfl⟩ := inner_loop cy sub
  obtain ⟨e,u,rfl⟩ := Finset.mem_image.mp m
  unfold selectCut
  split
  next h =>
    refine ⟨some e,?_,rfl⟩
    rintro f hf
    have he : e = f := Option.some.inj hf
    subst f
    rw [onEdges_eq] at h
    exact ⟨cyclic_iff.mpr ⟨E,c,u⟩,le_of_not_ge (fun y => h.1 ((P.proposition_local s).large _ y))⟩
  exact ⟨none,fun _ v => by contradiction,rfl⟩

lemma off_tree (ag : Agrees P t₁) (h : removed t₁ = some e₀) :
    e₀ ∉ Set.range (TreeVolume.label t₁.q) := by
  obtain ⟨e,u,rfl⟩ := Option.map_eq_some_iff.mp h
  rintro ⟨j,h⟩
  rw [onEdges_eq] at h
  have y : j.val = embedEdge t₁.J e := embed_inj H h
  exact (ag.1.ask e u).2 (y ▸ j.property)

lemma exempt (ag : Agrees P t₁) (sel : removed t₁ = selectCut P e₀) :
    ¬ (decode t₁).iq P e₀ := by
  rintro ⟨p,h,k⟩
  have w : weak P e₀ := ⟨h,k⟩
  rw [selectCut,ite_eq_left w] at sel
  obtain ⟨f,u,rfl⟩ := Finset.mem_image.mp p
  have q : f ∈ (decode t₁).U.edgeSet := ag.1.valid.2.2.2.2.2.2.2.2.2.2.2.1 u
  rw [←ag.1.frame.forest] at q
  exact off_tree ag sel ⟨⟨f,edgeSet_mono t₁.sub q⟩,rfl⟩

lemma selected_soft (s : Stop.Usable P ch C₀ C)
    (sel : removed t₁ = selectCut P e₀) : Soft P t₁ := by
  intro e h
  rw [removed,h,Option.map_some,selectCut] at sel
  split at sel
  next g =>
    have b := g.2
    rw [←Option.some.inj sel,onEdges_eq] at b
    have p : P.L.a = (pinParam bg t₁.i).a := by rw [Trial.L,s.choice]; rfl
    rwa [p] at b
  contradiction

lemma removed_eq (a : Route r H) :
    removed a = a.q.order.π.middle.map (embedEdge H) := by
  rw [removed,a.middle,Option.map_map]
  congr 1
  exact funext onEdges_eq

theorem excise (gr : Seed.Grown P bg I₀ J₀) (s : Stop.Usable P ch C₀ C)
    (tune : Tuned bg ch Mp C₀ A.n)
    (m : H ∈ Seed.retained P ch J₀) (y : J₀.verts)
    (cy : loopSet ⊤ S₀) (sub : (↑S₀ : Set _) ⊆ J₀.edgeSet) (mem : e₀ ∈ S₀) :
    ∃ t : Pass bg h₀ H, Agrees P t ∧ subgraph t = J₀ ∧ t.ξ.val.val = y.val ∧
      removed t = selectCut P e₀ ∧ Soft P t ∧ ¬ (decode t).iq P e₀ := by
  have u := retained_le m
  have v := Specification.within u.1
  obtain ⟨cut,ok,sel⟩ := lift_cut s.stop cy (J:=localize J₀ H) (by rw [v]; exact sub) mem
  obtain ⟨i,M,a⟩ := prepare s gr m v (Seed.rootAt y u.1) ok
  obtain ⟨p,q,b⟩ := a.compile u.2
  obtain ⟨t,h,_,e,r,l⟩ := gr.pass s tune m b ok
  have k : removed t = selectCut P e₀ := by
    rw [removed_eq,e,b.mid,Option.map_map]
    have eq : embedEdge H ∘ embedEdge (localize J₀ H) = onEdges (localize J₀ H) :=
      (funext onEdges_eq).symm
    rwa [eq]
  exact ⟨t,h,r,l,k,selected_soft s k,exempt h k⟩

end
end NewtonI.Spread
