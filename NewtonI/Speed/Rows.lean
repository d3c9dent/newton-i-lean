import NewtonI.Speed.Tests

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
variable {j₀ : ℕ}

lemma heavier (row : Row bg ρ h) (p : P.N^(-(1/3:ℝ)) ≤ R)
    (d : P.N^(1-ρ)*R^2 ≤ P.G.w e) : P.N^h ≤ P.G.w e :=
  (Real.rpow_le_rpow_of_exponent_le P.one (show h ≤ 1/3-ρ by
    linarith only [row.high,row.small])).trans ((VelocityTest.third P.nn p).trans d)

lemma w_or_d (he : P.q = qChoice bg err h₀) (l : Real.log P.N ≤ allowance bg A.n)
    (a : LightHit P e f₁) :
    ∃ j, P.N^(P.L.sigma/2) ≤ P.G.wQ e j ∧ P.N^(1-P.L.rho)*dyad j^2 ≤ P.G.w f₁ := by
  rcases a with ⟨j,u,w⟩|⟨j,u,w,b⟩
  · refine ⟨j,(Real.rpow_le_rpow_of_exponent_le P.one ?_).trans u,w⟩
    unfold LocalTestParams.sigma; linarith only [P.L.hlam_pos]
  exact ⟨j,secondary he l u b,w⟩

lemma tested (he : P.q = qChoice bg err h₀) (l : Real.log P.N ≤ allowance bg A.n)
    (k : e.Adj f₁) (a : LightHit P e f₁) :
    Alarm P (testParams bg).rho ((testParams bg).sigma/2) e f₁ := by
  obtain ⟨j,u,v⟩ := w_or_d he l a
  have y : P.L = testParams bg := by rw [Trial.L,he];rfl
  rw [y] at u v
  have hs : ((P.G.path e).shell j).Nonempty := by
    by_contra! r
    rw [Local.Edges.wQ,Extra.mass,r,measureReal_empty] at u
    exact (Real.rpow_pos_of_pos P.nn _).not_ge u
  obtain ⟨x,hx⟩ := hs
  obtain ⟨i,r⟩ := meet_at (P:=P) (e:=e) ((P.G.path e).clip_mem x) hx.2
  exact ⟨k,u.trans (bin_weight ..),heavier (ordinary bg) i v,dyad j,i,.inr v,r⟩

lemma tested_star (he : P.q = qChoice bg err h₀) (k : e.Adj f₁) (a : StarHit P e f₁) :
    Alarm P (testParams bg).rhoStar (lamStar bg) e f₁ := by
  have y : P.L = testParams bg := by rw [Trial.L,he];rfl
  unfold StarHit at a
  rw [y] at a
  obtain ⟨i,r⟩ := meet_at (P:=P) (e:=e) (R:=P.G.Q e) (s:=0) P.P.zero le_rfl
  exact ⟨k,heavier (star bg) i a.1,a.2,P.G.Q e,i,.inl a.1,r⟩


end
end NewtonI.Speed
