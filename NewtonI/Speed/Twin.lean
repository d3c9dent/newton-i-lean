import NewtonI.Seed.Probability
import NewtonI.Seed.Threshold
import CoulombR3.Section3.SpeedTwin

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Speed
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
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}
open NewtonI.Seed

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₀₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

open Specification (one_high another_high)
open VelocityTest (keptSet Two upEdge downEdge imageEdge sub_product)
variable {e₀ f : PairId A.n} {M x ζ ρ h : ℝ}
lemma keep_one (vc : Agrees P t) (ap : PrefixOK P ch C₀) (gt : rate bg t.cut < x)
    (p : e₀ ∈ (t.J.map H.hom).edgeSet)
    (l : P.N^x ≤ P.eventW e₀) :
    ∃ j ∈ keptSet t, P.N^x ≤ P.eventW j := by
  have h : 1 < P.N := P.G.N_one
  obtain ⟨i,u,rfl⟩ := upEdge p
  obtain ⟨j,v,z⟩ := one_high inf_le_left ((vc.high ap le_rfl).part t.tree t.held.connect)
    (Real.rpow_lt_rpow_of_exponent_lt h gt) u l
  exact ⟨_,downEdge v,z⟩

lemma keep_next (vc : Agrees P t) (ap : PrefixOK P ch C₀) (gt : rate bg t.cut < x)
    (p : e₀ ∈ (t.J.map H.hom).edgeSet) (ne : e₀ ≠ f)
    (l : P.N^x ≤ P.eventW e₀) :
    ∃ j ∈ keptSet t, P.N^x ≤ P.eventW j ∧ j ≠ f := by
  by_cases u : f ∈ (t.J.map H.hom).edgeSet
  · have h : 1 < P.N := P.G.N_one
    obtain ⟨i,v,rfl⟩ := upEdge p
    obtain ⟨k,_,rfl⟩ := upEdge u
    obtain ⟨j,y,z,b⟩ := another_high inf_le_left ((vc.high ap le_rfl).part t.tree t.held.connect)
      (Real.rpow_lt_rpow_of_exponent_lt h gt) (ne_of_apply_ne (imageEdge t) ne) v l
    exact ⟨_,downEdge y,z,fun e₀ => b ((embed_inj H).comp (embed_inj t.J) e₀)⟩
  obtain ⟨j,y,z⟩ := keep_one vc ap gt p l
  refine ⟨j,y,z,?_⟩
  rintro rfl
  exact u ((Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp y).2)

theorem earned {F : Finset (PairId A.n)} (sub : F ⊆ keptSet t)
    (paid : P.N^x ≤ ∏ e₀ ∈ F, P.eventW e₀)
    (l : Reduction.loss P.N (P.eventW) (t.J.map H.hom) ≤ ζ) :
    inverseTree t.q t.J (P.eventW) ≤ P.N^(ζ-x) := by
  exact sub_product P.G.N_one P.event_pos sub Finset.inter_subset_right paid l

lemma two_edges (vc : Agrees P t) (ap : PrefixOK P ch C₀) (gt : rate bg t.cut < x)
    (g' : rate bg t.cut < M)
    (p : e₀ ∈ (t.J.map H.hom).edgeSet)
    (l : P.N^M ≤ P.eventW e₀)
    (pair : Two (t.J.map H.hom) (P.eventW) (P.N^x))
    (loss : Reduction.loss P.N (P.eventW) (t.J.map H.hom) ≤ ζ) :
    inverseTree t.q t.J (P.eventW) ≤ P.N^(ζ-(M+x)) := by
  obtain ⟨j,u,t⟩ := keep_one vc ap g' p l
  obtain ⟨i,b,z,q⟩ := pair.other j
  obtain ⟨k,v,c,y⟩ := keep_next vc ap gt b z q
  have np : 0 < P.N := P.nn
  refine earned (F:={j,k}) (Finset.insert_subset u (Finset.singleton_subset_iff.mpr v)) ?_ loss
  · rw [Real.rpow_add np,Finset.prod_pair y.symm]
    exact mul_le_mul t c (by positivity) ((by positivity : (0:ℝ) ≤ P.N^M).trans t)

lemma one_edge (vc : Agrees P t) (ap : PrefixOK P ch C₀) (gt : rate bg t.cut < x)
    (p : e₀ ∈ (t.J.map H.hom).edgeSet)
    (l : P.N^x ≤ P.eventW e₀)
    (loss : Reduction.loss P.N (P.eventW) (t.J.map H.hom) ≤ ζ) :
    inverseTree t.q t.J (P.eventW) ≤ P.N^(ζ-x) := by
  obtain ⟨j,u,t⟩ := keep_one vc ap gt p l
  exact earned (F:={j}) (by simpa using u) (by simpa using t) loss

end
end NewtonI.Speed




