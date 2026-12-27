import NewtonI.Tree.Lost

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
variable {M : ℝ}
open TreeVolume
variable {j₁ : Ed q}

lemma light_floor (c : Scheme bg h₀ p q x d) (a : Ready P ch Mp C₀ p l (pad q v) t₀)
    (s : Restore.Equipped bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (ht : t ∈ P.P.J) (hw : P.G.w e ≤ P.N^d) :
    P.N^(-(1/2:ℝ)-d) ≤ (P.G.path e).r t := by
  have room := s.room p.i a.script.valid.1 m P a.choice
  have tr := (a.word a.toPrefixOK s.toTuned m).tl
  have b : A.b^204 ≤ Restore.pinSize bg p.i P.N := by
    apply Restore.price_of_reserve s.reserved a.choice a.script.valid.1
    unfold Restore.ceiling loadExponent centrePow
    omega
  have z : (P.G.path e).Z ≤ Restore.pinSize bg p.i P.N :=
    (mul_le_of_le_one_left (log_pos_of_three_le P.P.sample).le P.P.a.one).trans room.log
  have u : A.b^204 * (P.G.path e).Z ≤ P.N^d := by
    refine (mul_le_mul b z (P.G.path e).ZZ.le (by linarith [room.min])).trans ?_
    rw [Restore.pinSize,← Real.rpow_add P.nn]
    exact Real.rpow_le_rpow_of_exponent_le P.one
      (by linarith only [Restore.gap_d c.band.1 a.script.valid.1,pinLevels_pos bg (p.i+1)])
  have bd := P.inv_le_spikeU (e:=e) a.stop tr ht
  have cost : (P.spikeU e)^2 ≤ (P.N^(1/2+d))^2 := by
    rw [P.spikeU_sq,mul_right_comm _ P.N]
    apply (mul_le_mul (mul_le_mul_of_nonneg_right u P.nn.le)
      hw (P.G.ww e).le (mul_nonneg (Real.rpow_nonneg P.nn.le _) P.nn.le)).trans_eq
    rw [← Real.rpow_add_one P.nn.ne',←Real.rpow_add P.nn,←Real.rpow_mul_natCast P.nn.le]
    congr 1
    push_cast
    ring
  have r : P.invR e t ≤ P.N^(1/2+d) :=
    bd.trans (le_of_sq_le_sq cost (Real.rpow_nonneg P.nn.le _))
  rw [show -(1/2:ℝ)-d = -(1/2+d) by ring,Real.rpow_neg P.nn.le]
  exact (inv_le_comm₀ (Real.rpow_pos_of_pos P.nn _) ((P.G.path e).rad _ ht)).mpr r

lemma lost_floor (c : Scheme bg h₀ p q x d) (a : Ready P ch Mp C₀ p l (pad q v) t₀)
    (s : Restore.Equipped bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (o : Orientation q) (g : lost q j₁) :
    P.N^(-(1/2:ℝ)-d) ≤ ‖(pre (v j₁,actual o v P j₁)).2.1‖ := by
  rw [edge_rad]
  exact light_floor c a s m (edge_clock c.toFrame a j₁) (lost_price c a.script o g)

lemma box_eq {N : ℝ} (n : 0 < N) (d : ℝ) : boxScaleP0 N d = Restore.coarse N d :=
  (Real.rpow_add n _ _).symm

lemma box_small {N : ℝ} (n : 1 ≤ N) (b : Restore.Band bg d) :
    N⁻¹ ≤ boxScaleP0 N d ∧ boxScaleP0 N d ≤ N^(-(1/3:ℝ)) := by
  have s := span_small b
  rw [box_eq (zero_lt_one.trans_le n),Restore.coarse,← Real.rpow_neg_one]
  exact ⟨Real.rpow_le_rpow_of_exponent_le n (by linarith),
    Real.rpow_le_rpow_of_exponent_le n (by linarith)⟩

end
end NewtonI.Tree
