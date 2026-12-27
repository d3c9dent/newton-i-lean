import NewtonI.Tree.TrueRate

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

lemma raw_W {Y : Pulse} (_ht : j.1 ∈ Y.J) (F : PriceData)
    (hr : Y.r j.1 = ‖j.2.1‖) (hq : Y.q j.1 = TreeVolume.scale F.N j.2) :
    Y.m * FreePin.W F.N ‖j.2.1‖ ‖j.2.2‖ = Y.W j.1 := by
  unfold TreeVolume.scale at hq
  rw [Pulse.W,Pulse.D,hr,hq,FreePin.W]
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma debit_true {Y : Pulse} (E : Weights.Extra Y) (ht : j.1 ∈ Y.J)
    (T : F.T = Y.T) (g : F.N = Y.N)
    (hr : Y.r j.1 = ‖j.2.1‖) (hq : Y.q j.1 = TreeVolume.scale F.N j.2)
    (h : E.Λ ≤ F.lift ‖j.2.2‖) (d₀ : E.B j.1 ≤ D j.1) :
    E.ω.f j.1 ≤ F.lift ‖j.2.2‖ * (Y.m * F.debit D j) / Y.Z := by
  have t : F.len = Y.ℓ := by rw [PriceData.len,T,g]
  have w := raw_W ht F hr hq
  have b : Y.m * F.debit D j = Y.rate j.1 + D j.1 * Y.W j.1 := by
    rw [PriceData.debit,t,Pulse.rate,Pulse.i,hr,←w]
    ring
  rw [b,mul_add,add_div, mul_div_assoc]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right h (div_nonneg (Y.rate_nn ht) Y.ZZ.le)
  apply div_le_div_of_nonneg_right _ Y.ZZ.le
  exact (mul_le_mul d₀ (Y.D_W ht) (Y.D_nn ht) ((E.nn _ ht).trans d₀)).trans
    (le_mul_of_one_le_left (mul_nonneg ((E.nn _ ht).trans d₀) (Y.W_nn ht)) (E.one.trans h))

lemma rate_pos {Y : Pulse} (E : Weights.Extra Y) (ht : j.1 ∈ Y.J)
    (T : F.T = Y.T) (g : F.N = Y.N) (p : F.Z = Y.Z)
    (hr : Y.r j.1 = ‖j.2.1‖) (hq : Y.q j.1 = TreeVolume.scale F.N j.2)
    (w : F.inPos j) (h : E.Λ ≤ F.lift ‖j.2.2‖) (d₀ : E.B j.1 ≤ D j.1) :
    ENNReal.ofReal (E.ω.f j.1) ≤
      toll j * (ENNReal.ofReal F.N⁻¹ * F.ordinary D j) := by
  have hn : 0 < F.N := g.symm ▸ Y.nn
  have hz : 0 < F.Z := p.symm ▸ Y.ZZ
  rw [PriceData.ordinary]
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right
    (mul_le_mul_right (le_add_left le_rfl) _) _) _)
  rw [PriceData.plus,indicator_of_mem (show j ∈ Set.ofPred F.inPos from w),toll,
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (debit_true E ht T g hr hq h d₀).trans_eq ?_
  rw [kernelV,Pulse.m,←p,←g]
  field_simp

lemma edge_window (c : Frame p q) (a : Ready P ch Mp C₀ p l (pad q v) t₀)
    (m : Matches bg A A.n) (r : P.traceSize) (li : P.light) (o : Orientation q) (i : Ed q) :
    (priceData A bg ch P.P.a.a).window (pre (v i,actual o v P i)).2 := by
  have ht := edge_clock c a i
  have g : (priceData A bg ch P.P.a.a).floorR = lowerR P.N P.q.df := by rw [a.choice];rfl
  rw [PriceData.window,g,edge_rad]
  have vel : ‖(pre (v i,actual o v P i)).2.2‖ ≤ A.b^2 := by
    change ‖P.P.V (o.child i).val (max (v i) 0) - P.P.V (o.father i).val (max (v i) 0)‖ ≤ _
    refine (norm_sub_le _ _).trans ((add_le_add (P.speed_b a.stop li _ ht)
      (P.speed_b a.stop li _ ht)).trans ?_)
    linarith only [P.scale_cost r]
  exact ⟨radius_floor a.stop r _ ht,radius_up a.toPrefixOK m li _ ht,vel⟩

end
end NewtonI.Tree

