import NewtonI.Speed.One
import NewtonI.Seed.Start
import CoulombR3.Section3.SpeedPrice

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

structure Alarm (P : Trial A) (ρ h : ℝ) (e f : Edge A.n) : Prop where
  touch : e.Adj f
  first : P.N^h ≤ P.G.w e
  second : P.N^h ≤ P.G.w f
  close : ∃ r : ℝ, P.N^(-(1/3:ℝ)) ≤ r ∧
    (P.N^(1-ρ)*r^2 ≤ P.G.w e ∨ P.N^(1-ρ)*r^2 ≤ P.G.w f) ∧
    (1 ≤ r ∨ Meet P r e.l e.r)

lemma root_graph (a : e.Adj f₁) (hl : 1 ≤ P.G.w e) (hr : 1 ≤ P.G.w f₁) (bg : Background) :
    ∃ I : Full A.n, InitialGraph P bg I ∧ Reduction.edges I = {key e,key f₁} ∧
       loss P.N P.eventW I = 0 := by
  obtain ⟨I,c,b⟩ := Trial.local_graph a
  have u : loss P.N P.eventW I = 0 := by
    apply Finset.sum_eq_zero
    intro i m
    rw [b] at m
    have v : 1 ≤ P.eventW i := by
      rcases Finset.mem_insert.mp m with rfl|x
      · rwa [Singles.edge_weight]
      rw [Finset.mem_singleton.mp x,Singles.edge_weight];exact hr
    exact max_eq_left (neg_nonpos.mpr
      (div_nonneg (Real.log_nonneg v) (Real.log_nonneg P.one)))
  refine ⟨I,⟨c,fun i _ => P.event_pos i,?_,by rw [u];norm_num⟩,b,u⟩
  rw [←card_edges,b]
  exact (Finset.card_insert_le ..).trans (by simp)

lemma Alarm.initial (a : Alarm P ρ h e f₁) (row : Row bg ρ h) :
    ∃ I : Full A.n, InitialGraph P bg I ∧ Reduction.edges I = {key e,key f₁} ∧
       loss P.N P.eventW I = 0 :=
  root_graph a.touch ((Real.one_le_rpow P.one row.gap.2.le).trans a.first)
    ((Real.one_le_rpow P.one row.gap.2.le).trans a.second) bg

lemma Alarm.twin (a : Alarm P ρ h e f₁)
    (m : key e ∈ J.edgeSet) (w : key f₁ ∈ J.edgeSet) : Two J P.eventW (P.N ^ h) :=
  ⟨key e,m,key f₁,w,fun b => a.touch.1 (key_injective b),by rw [Singles.edge_weight];exact a.first,
    by rw [Singles.edge_weight];exact a.second⟩

lemma Alarm.large (a : Alarm P ρ h e f₁)
    (m : key e ∈ J.edgeSet) (w : key f₁ ∈ J.edgeSet) : ∃ i ∈ J.edgeSet, P.N^(1/3-ρ) ≤ P.eventW i := by
  obtain ⟨r,l,f,_⟩ := a.close
  have t := VelocityTest.third (ρ:=ρ) P.nn l
  rcases f with b|b
  · exact ⟨_,m,by rw [Singles.edge_weight]; exact t.trans b⟩
  exact ⟨_,w,by rw [Singles.edge_weight]; exact t.trans b⟩

lemma q_small (l : P.N^(-(1/3:ℝ)) ≤ R) (u : P.N^(1-ρ)*R^2 ≤ P.N^M) (bg : Background) :
    R ≤ width bg P.N M ρ := by
  have h : R^2 ≤ P.N^(M-(1-ρ)) := by
    rw [Real.rpow_sub P.nn,le_div_iff₀ (Real.rpow_pos_of_pos P.nn _),mul_comm]
    exact u
  have e : 0 < R := (Real.rpow_pos_of_pos P.nn _).trans_le l
  have s := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq e.le,Real.sqrt_eq_rpow,←Real.rpow_mul P.nn.le] at s
  exact s.trans (Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [nu_pos bg]))


end
end NewtonI.Speed

