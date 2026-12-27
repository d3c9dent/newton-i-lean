import NewtonI.Tree.TruePlus

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Tree
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 95000
open NewtonI.Particles Physical Physical.Trial
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open CoulombR3.Section3.Coordinates.Range
open Sync Reduction.Blocks Replay TreeVolume
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d s C : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {r : TreeVolume.Rows q x} {use : Set (Ed q)}
  {j : Extra q x → Cell} {a₀ : CoulombR3.Section2.Particles.State A.n}
  {z₀ z₁ : Phases H.verts} {w : FixedLabels p}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
attribute [local instance high] Replay.liveEq

variable {G B : ℝ}
open Restoration (castPin)
variable {e f : Edge A.n} {t : ℝ}
open Weights

variable {F : PriceData} {D : ℝ → ℝ} {a : ℝ} {j₀ : RoughPin}
open PriceData
variable {u₁ : R3} {r₀ : ℝ}
variable {j : RoughPin} {J : Set ℝ} {z₂ : PhasePoint} {k : ℕ}
open MeasureTheory

lemma rate_split {s d : ℝ} (b : Weights.Density s d) {t : ℝ} (ht : t ∈ Icc (-d) s)
    {x : ℝ≥0∞}
    (hn : t ≤ 0 → ENNReal.ofReal (b.init / d) ≤ x)
    (hp : 0 < t → ENNReal.ofReal (b.f t) ≤ x) :
    (pulseSignal b).rate t ≤ x := by
  simp only [pulseSignal,timeRate,Pi.add_apply]
  rcases le_or_gt t 0 with h|h
  · rw [indicator_of_mem (show t ∈ Icc (-d) 0 from ⟨ht.1,h⟩),
      indicator_of_notMem (show t ∉ Ioc 0 s from fun m => h.not_gt m.1),add_zero]
    exact hn h
  rw [indicator_of_mem (show t ∈ Ioc 0 s from ⟨h,ht.2⟩),
    indicator_of_notMem (show t ∉ Icc (-d) 0 from fun m => h.not_ge m.2),zero_add]
  exact hp h

theorem ordinary_rate (c : Frame p q) (a : Ready P ch Mp C₀ p l (pad q v) t₀)
    (m : Matches bg A A.n) (r : P.traceSize) (li : P.light) (o : Orientation q) (i : Ed q)
    (back : P.P.a.a = F.a) (data : F = priceData A bg ch F.a)
    (prof : 0 < v i → (P.G.extra (physicalEdge P q i)).B (v i) ≤ D (v i)) :
    (treeSignal P q i).rate (v i) ≤ toll (v i,actual o v P i) *
      (ENNReal.ofReal P.N⁻¹ * F.ordinary D (v i,actual o v P i)) := by
  let E := physicalEdge P q i
  let j : RoughPin := (v i,actual o v P i)
  have h : F = priceData A bg ch P.P.a.a := by rw [back];exact data
  have z : F.Z = (P.G.path E).Z := by
    rw [h,PriceData.Z]
    change ch.A₀*Real.log P.N = P.P.a.A₀*Real.log P.N
    rw [a.clock]
  have n : F.N = P.N := by rw [h];rfl
  have ht : v i ∈ Icc (-(P.G.path E).d) P.P.s := edge_horizon c a i
  have bound : (P.G.extra E).Λ ≤ F.lift ‖j.2.2‖ :=
    h.symm ▸ active_pay (u:=j.2.2) a.toPrefixOK r ht.2 (edge_speed P o i)
  have rad : (P.G.path E).r (max (v i) 0) = ‖(pre j).2.1‖ := (edge_rad P o i).symm
  have scale : (P.G.path E).q (max (v i) 0) = TreeVolume.scale F.N (pre j).2 := by
    rw [n]; exact (edge_scale P o i).symm
  have win : F.window (pre j).2 := by rw [h];exact edge_window c a m r li o i
  rw [←n]
  apply rate_split (P.G.extra E).ω ht
  · intro hn
    rw [max_eq_right hn] at rad scale
    have w : F.inNeg j := by
      have bs : band F.N F.a (pre j).2 = (P.G.path E).d := by
        rw [Pulse.d,rad,show (P.G.path E).Q = _ from scale,band,←back]
        rfl
      exact ⟨win,by rw [bs];exact ⟨ht.1,hn⟩⟩
    exact rate_neg (j:=j) _ n back.symm z rad scale w bound D
  intro hp
  have eq : pre j = j := by simp [pre,j,min_eq_right hp.le]
  rw [max_eq_left hp.le,eq] at rad scale
  rw [eq] at win
  have T : F.T = A.T := by rw [h]; rfl
  have fit : F.inPos j := ⟨win,hp,T.symm ▸ ht.2.trans P.P.duration⟩
  exact rate_pos (j:=j) _ ⟨hp.le,ht.2⟩ T n z rad scale fit bound (prof hp)
end
end NewtonI.Tree
