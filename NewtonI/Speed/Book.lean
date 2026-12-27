import NewtonI.Speed.Accept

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
   {t₀ : H.verts → ℝ}
   {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}
open NewtonI.Seed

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
lemma admission (w : Venue X E ch Mp C₀ C a) (hy : y ∈ E)
    (cap : 2*bg.M ≤ allowance bg A.n) (row : Row bg ρ h)
    (act : Alarm (X y) ρ h e f₁) (b : Stop.Known X (qChoice bg err h₀) σ) :
    Explained (board b ρ h) (X y) ch Mp y := by
  let P := X y
  have s := w.prior y hy
  obtain ⟨I,i,eq,l⟩ := act.initial row
  obtain ⟨J,g⟩ := Seed.grow s w.tuned i
  have incl : I ≤ J := g.ended.2.2.1
  have m : key e ∈ J.edgeSet := VelocityTest.sub_edge incl
    ((Set.Finite.mem_toFinset _).mp (show key e ∈ Reduction.edges I by rw [eq]; simp))
  have q : key f₁ ∈ J.edgeSet := VelocityTest.sub_edge incl
    ((Set.Finite.mem_toFinset _).mp (show key f₁ ∈ Reduction.edges I by rw [eq]; simp))
  obtain ⟨i,lo,hi,j,hj,u⟩ := mesh s (act.large m q) row.small
  have at0 := act.young row w.cal w.matched s cap m q g.ended.2.1 hi lo
  refine explained g s w.tuned w.matched ?_
  intro H t agr eJ cut
  subst J
  have paid : coreInv P t ≤ P.N ^ purchase bg (exponent bg i) h := by
    have r : rate bg t.cut = Restore.bPlus bg := by rw [cut]; rfl
    exact two_edges agr s.toPrefixOK (r.trans_lt row.gap.1)
      (r.trans_lt (row.implies lo).2) hj u (act.twin m q)
      (g.loss_small (l.trans_le (alpha_pos bg).le))
  obtain ⟨u,v,eu,ev⟩ := endpoints t m
  rw [←eu,←ev] at at0
  have ne : u ≠ v := by rintro rfl; exact e.ne (eu.symm.trans ev)
  rcases le_total (height t u) (height t v) with dp|dp
  · exact board_select (b₀:=b) (ρ:=ρ) (h:=h) (u:=u) (v:=v) g.size i ⟨⟨cut,ne,dp,lo⟩,hi,at0⟩ paid
  rw [norm_sub_rev] at at0
  exact board_select (b₀:=b) (ρ:=ρ) (h:=h) (u:=v) (v:=u) g.size i ⟨⟨cut,ne.symm,dp,lo⟩,hi,at0⟩ paid



end
end NewtonI.Speed

