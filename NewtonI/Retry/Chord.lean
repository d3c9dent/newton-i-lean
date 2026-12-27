import NewtonI.Retry.Gate
import CoulombR3.Section3.SpeedBranches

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
variable {menu : Menu A bg h₀ k}
variable {f₁ : Edge A.n} {R : ℝ}
variable {j₀ : ℕ}
open Specification (closed shrink twig_dist twig_parent twig_child shrink_matches)
variable {L : RoughSpatialField} {kit : Kit} {graph : SimpleGraph t.J.verts}
  {data : RoughFieldData kit.Tbar kit.T} {marks : Finset (Ed t.q)}

open VelocityTest (InternallyTree)
lemma litAll.inside (l : litAll P t) {x y : H.verts} (m : t.J.Adj x y) : Live P x y := by
  have p : (subgraph t).Adj x.val y.val := ⟨x,y,m,rfl,rfl⟩
  exact (l.2 s(x.val,y.val) p).trans_eq (P.event_pair (fun h => (t.J.adj_sub m).ne (Subtype.ext h)))

lemma light_one (l : litAll P t) (w : Window P ch Mp t d v₁) (h : ¬InternallyTree t) :
    OneTest bg t.turn t.tree P v₁ := by
  unfold InternallyTree at h
  push Not at h
  obtain ⟨x,y,p,b⟩ := h
  refine ⟨x,y,t.J.adj_sub p,b,l.inside p,?_⟩
  intro _ e m
  have i := VelocityTest.trace_edge (a:=t) (u:=⟨x,t.J.edge_vert p⟩)
    (v:=⟨y,t.J.edge_vert p.symm⟩) (j:=e) m
  rw [t.turn.names] at i
  exact ⟨l.inside i,edgeException_point _ _ ((w.good e).resolve_right (fun a => b (a.1 p)))⟩

open Specification (save)
def chordBid (b : Stop.Known X (qChoice bg err h₀) σ) (t : Pass bg h₀ H) :=
  flatBid t.q (fun P => litAll P t) (litB b t) (purchase bg)

lemma chord_price (b : Stop.Known X (qChoice bg err h₀) σ) (t : Pass bg h₀ H)
    (h : ¬InternallyTree t) (d : Badge A t) :
    Whole X ch Mp C₀ C a t d (chordBid b t) := by
  let L := fun _ : Inside t => power A.n (purchase bg)
  refine ⟨start t,L,measurable_const,fun _ _ _ => le_rfl,?_⟩
  intro J f Q v _ _ Z md live
  rw [Seed.marginal,mul_min]
  refine le_min ?_ (md.byStamps f L)
  rcases Z.eq_empty_or_nonempty with i|⟨z,m⟩
  · subst Z;simp [integrate]
  obtain ⟨P,k,w⟩ := live z m
  have l : litAll P t := k ▸ (show litAll (X P.P.x) t from w.gate)
  have a₁ : AdmitsPins ch Mp C₀ (decode t) t.q.order.moves t.turn t.origin ∅ a (rate bg t.cut)
      (dial (start t)) Z (OneTest bg t.turn t.tree) := by
    intro x z m
    obtain ⟨P,e,q⟩ := live _ m
    have ll : litAll P t := e ▸ (show litAll (X P.P.x) t from q.gate)
    exact ⟨P,_,q.seen,light_one ll q.reg h⟩
  have g := (md.gains.single _ _ md.meas a₁).2
  refine le_trans (b:=Seed.photoLaw Q ch a t ∅ Z * power A.n (purchase bg)) ?_
    ((mul_le_mul_left g _).trans ?_)
  · rw [mul_comm]
    unfold integrate Seed.photoLaw
    rw [←setLIntegral_const,←lintegral_indicator md.meas]
    apply lintegral_mono
    intro z
    by_cases z₀ : z ∈ Z
    · rw [indicator_of_mem z₀,indicator_of_mem z₀]
      exact min_le_left ..
    rw [indicator_of_notMem z₀,indicator_of_notMem z₀]
  unfold Coarse.price
  rw [mul_assoc, Nat.cast_one]
  refine mul_le_mul' ((Seed.full f t f.rough).trans
    (le_self_pow₀ (one_le_pow₀ f.one) (by decide))) ?_
  exact (power_plus (show 0 < (A.n:ℝ) from Q.nn) _ _).ge.trans (power_le Q.one (rebate t l.1))


end
end NewtonI.Retry





