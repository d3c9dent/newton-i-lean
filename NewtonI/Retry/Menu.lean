import NewtonI.Retry.Price
import NewtonI.Retry.Chord
import CoulombR3.Section3.SpeedReturnTest

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Retry
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
   {t₀ : H.verts → ℝ}
   {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}
open NewtonI.Seed
open NewtonI.Speed

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

open VelocityTest (keptSet Two upEdge downEdge imageEdge sub_product)
variable {e₀ f : PairId A.n} {M x ζ ρ h : ℝ}
open VelocityTest (code code_mem place)
variable {i₀ i₁ : Fin A.n} {r₀ s W : ℝ}
variable {P₁ : Trial A} {z' : TreeVolume.Config (Ed t.q)}
  {u v y₁ : t.J.verts}
open Specification (twig)
variable {b b' : t.J.verts → RoughPin} {z₀ : PhasePoint}
open Specification (replant_at)
variable {S : Set (Inside t)} {j : Core t.q t.J}
open NewtonI.Tree.PriceData
open VelocityTest (many)
variable {K : ℝ≥0∞}
open Specification (insideCost)
variable {test : Trial A → Prop} {b₀ : Stop.Known X (qChoice bg err h₀) σ}

variable {f₁ : Edge A.n} {R : ℝ}
variable {j₀ : ℕ}
open Specification (closed shrink twig_dist twig_parent twig_child shrink_matches)
variable {L : RoughSpatialField} {kit : Kit} {graph : SimpleGraph t.J.verts}
  {data : RoughFieldData kit.Tbar kit.T} {marks : Finset (Ed t.q)}

open VelocityTest (Trips trip_count ordinary_incoming InternallyTree)
lemma incoming (m : key e ∈ (t.J.map H.hom).edgeSet) (h : InternallyTree t) :
    ∃ (j : Ed t.q) (u v : t.J.verts), u.val = t.turn.child j ∧ v.val = t.turn.father j ∧
      t.J.Adj u.val v.val ∧ s(code t u,code t v) = key e := by
  change (t.J.map H.hom).Adj e.l e.r at m
  obtain ⟨x,y,b,p,q⟩ := m
  let j : Ed t.q := ⟨s(x,y),h b⟩
  rcases Sym2.eq_iff.mp (show s(x,y) = _ from t.turn.names j) with r|r
  · exact ⟨j,⟨x,t.J.edge_vert b⟩,⟨y,t.J.edge_vert b.symm⟩,r.1,r.2,b,
      Sym2.eq_iff.mpr (.inl ⟨p,q⟩)⟩
  exact ⟨j,⟨y,t.J.edge_vert b.symm⟩,⟨x,t.J.edge_vert b⟩,r.2,r.1,b.symm,
    Sym2.eq_iff.mpr (.inr ⟨q,p⟩)⟩
abbrev Trip (t : Pass bg h₀ H) := Trips t.twigs t.entry
def count (bg : Background) := Specification.menuBound (seedLimit bg + 1) + 1

def dummyB (X : Sample A.n → Trial A) (t : Pass bg h₀ H) :=
  flatBid t.q (fun _ => False) (X:=X) (Known.const False) 0

def menu (b : Stop.Known X (qChoice bg err h₀) σ) : Menu A bg h₀ (count bg) :=
  fun _ t j =>
    if InternallyTree t then
      if h : j.val < Fintype.card (Trip t) then
        let p := (Fintype.equivFin (Trip t)).symm ⟨j.val,h⟩
        bid b t p.val.1 p.val.2.1 p.val.2.2
      else dummyB X t
    else chordBid b t

lemma prices (w : Venue X E ch Mp C₀ C a) (f : Extra ch C₀ a A.n)
    (b : Stop.Known X (qChoice bg err h₀) σ) (t : Pass bg h₀ H)
    (i : Fin (count bg)) (d : Badge A t) :
    Whole X ch Mp C₀ C a t d (menu b H t i) := by
  rw [menu]
  split
  · split
    · exact price w f ((Fintype.equivFin (Trip t)).symm _).property d
    · apply PricedOn.whole
      apply flat_priced (x:=0) w.cal f.ready w.matched (start t) _ (fun _ => rfl)
      rintro _ _ _ ⟨y,hy⟩ _ h
      obtain ⟨_,_,_,p,_⟩ := h _ hy
      exact (show False from p.gate).elim
  exact chord_price b t (by assumption) d

lemma deliver (sz : (subgraph t).edgeSet.ncard ≤ seedLimit bg) (cut : t.cut = none)
    (ht : InternallyTree t) (m : key e ∈ (subgraph t).edgeSet)
    (low : (X y).G.w e ≤ threshold (X y).N)
    (ret : (X y).N^(-(1/1000:ℝ)) ≤ (X y).G.R e)
    (k : coreInv (X y) t ≤ (X y).N^purchase bg) :
    ∃ i, ∀ U, Covers (X y) t (menu b₀ H t i) y U 1 := by
  obtain ⟨j,u,v,cu,fv,_,eq⟩ := incoming m ht
  obtain ⟨σ,hσ⟩ := getMarks (X y) t.turn
  have not : j ∉ σ := by
    intro hj
    have w := hard_event ((hσ j).mp hj)
    rw [←cu,←fv,show s(u.val.val,v.val.val) = key e from eq,Singles.edge_weight] at w
    exact low.not_gt w
  let a : Trip t := ⟨(shrink t.J σ,u,v),ordinary_incoming (sub:=t.twigs) (root:=t.entry) (tree₀:=t.tree) t.away σ not cu fv⟩
  let i := Fintype.equivFin _ a
  have d := trip_count (sub:=t.twigs) (root:=t.entry) (Route.inside_size sz)
  have z : i.val < Fintype.card (Trip t) := i.isLt
  refine ⟨⟨i.val,lt_trans z (Nat.lt_succ_of_le d)⟩,fun _ => ?_⟩
  rw [menu,ite_eq_left (@ht),dite_eq_left z]
  simp only [i,Fin.eta,Equiv.symm_apply_apply]
  exact flat_covers _ ⟨cut,same_marks hσ,e,eq,ret⟩ k


end
end NewtonI.Retry


