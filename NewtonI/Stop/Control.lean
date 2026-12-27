import NewtonI.Stop.Probe
import NewtonI.Stop.Arms
import NewtonI.Occupation.Weight

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Stop
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp : ℕ} {i j : Fin A.n} {e f : Edge A.n} {s t u : ℝ}

open NewtonI.Coordinates Physical.PinLedger Physical.SyncPin NewtonI.Tree
open Coarse.Single
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

variable {F : NewtonBackground} (s₀ : Prices F ch Mp C₀ a C D A.n)
  (m : Matches bg A A.n) (q : P.q = qChoice bg err h₀)
  (v : P.rankControl (ranks bg err h₀) ch.c ch.B)

include s₀ m q v in
theorem control :
    Mask.Star P.G.w P.q.K ∧
    (∀ e f, P.G.adj e f → P.G.w e * P.G.w f ≤ P.N^(1+P.L.deltaStar)) ∧
    FanExtendedTree P.w P.ws (P.N^(2:ℝ)) ∧
    (P.Stopped → P.Control (armPower ch.c)) := by
  obtain ⟨t,b,r,_⟩ := s₀.nodes.base.graphs rfl P v
  have l : dTree bg err ≤ 1 := ch.hTree.le.trans (by norm_num)
  have k : P.q.K ≤ k1 bg err := by rw [q]; exact k1_ge_K0 bg err
  have j : dTree bg err ≤ P.L.deltaStar := by rw [Trial.L,q]; exact ch.hTreeStar
  refine ⟨star t l k,adjacent b j,P.fan_of_small t l (k1_ge_lim ..),
    fun p => ⟨p,?_,P.trees_of_small t l k,arms r,arm_nn _,?_⟩⟩
  · rw [Trial.traceSize,q,m.2.2.1,m.2.2.2.1,m.2.2.2.2.1]
    exact s₀.nodes.traceOk
  rw [q,m.2.2.2.2.2.2]
  exact s₀.scale

def Accurate (A : Cover.Family) (ch : FixedChoice bg err h₀) (C : ℝ) (x : State A.n) :=
  ∀ P : Trial A, P.q = qChoice bg err h₀ → P.P.x = x → P.Stopped →
    P.rankControl (ranks bg err h₀) ch.c ch.B → P.BulkBounds (armPower ch.c) C

include s₀ m in
theorem accurate (hF : A.D.B = F) (hb : A.b = (qChoice bg err h₀).b A.n)
    {Ω : Type} [MeasurableSpace Ω] (S : NewtonSample A.D.B A.n Ω) :
    High S.P (Real.exp (-((A.n:ℝ)^gamma bg err)))
      (fun x => Accurate A ch C (fun i => S.Z i x)) := by
  apply (s₀.probes A m hF hb S).mono
  intro x h P eq ini p r
  obtain ⟨_,_,_,g⟩ := control s₀ m eq r
  refine P.proposition_bulk (g p) (S:=S) (ω:=x)
    (fun i => congrFun ini i) s₀.posC.le s₀.posD.le ?_ ?_ ?_
  · rw [eq]; exact h.2
  · rw [eq]; exact h.1
  rw [eq,m.2.2.1,m.2.2.2.1]
  exact s₀.mask

theorem terminal_eventual (ch : FixedChoice bg err h₀) (b : 2 ≤ ch.B) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family}, A.n = n → ∀ P : Trial A,
      P.rankControl (ranks bg err h₀) ch.c ch.B →
        P.Terminal (ranks bg err h₀) ch.c ch.B := by
  have h := proposition_terminal (ranks bg err h₀) ch.hc
    (ch.hCut.trans_le (selectionCut29_one _))
  filter_upwards [h] with n a A hn P p
  exact a hn P ch.B b p

end
end NewtonI.Stop
