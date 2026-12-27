import NewtonI.Tree.BridgeFloor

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

lemma rate_comparison (h : F.Sound) (g : 0 ≤ M)
    (hh : ∀ t ∈ Ioc 0 F.T, 0 ≤ D t ∧ D t ≤ M) (j : RoughPin) :
    F.ordinary D j ≤ ENNReal.ofReal (boost F M) *
      rate F.N F.a F.len F.A₀ F.T (pre j) := by
  refine (compare_free h g hh j).trans (mul_le_mul_right ?_ _)
  rw [free]
  split
  · exact le_rfl
  exact bot_le

lemma tree_mark (c : Frame p q) (a : Ready P ch Mp C₀ p l (pad q v) t₀)
    (s : Restore.Equipped bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (o : Orientation q) (li : P.light) (i : Ed q) (r : ℝ) (hr : 2*rangeX bg h₀ ≤ r)
    (sp : ‖(actual o v P i).2‖ ≤ r) :
    TreeVolume.Mark P.N r (pre (v i,actual o v P i)).2 := by
  have w := edge_window c a m (a.word a.toPrefixOK s.toTuned m).tl li o i
  have sh := Trial_price_sound a.toPrefixOK m
  have lo := (P.G.path (physicalEdge P q i)).scale_lower _ (edge_clock c a i)
  refine ⟨P.P.sample,sh.radius.trans hr,window_pos sh w,?_,w.2.1.trans hr,sp⟩
  rw [edge_scale]
  rw [Pair.scale,neg_div] at lo
  exact lo

lemma slow_mark (c : Frame p q) (a : Ready P ch Mp C₀ p l (pad q v) t₀)
    (s : Restore.Equipped bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (o : Orientation q) (li : P.light) (i : Ed q)
    (sp : v i ∉ P.speedBad (physicalEdge P q i)) :
    TreeVolume.Mark P.N (2*rangeX bg h₀) (pre (v i,actual o v P i)).2 := by
  refine tree_mark c a s m o li i _ le_rfl ?_
  rw [edge_speed,rangeX,←cvel_eq a.toPrefixOK m,←m.2.2.2.1]
  apply (not_lt.mp sp).trans
  change 2 * P.Cvel + 2 ≤ _
  linarith [A.mass]

def bridgePrice (F : PriceData) (M d : ℝ) :=
  ENNReal.ofReal (boost F M) * ENNReal.ofReal
    (TreeVolume.surcharge F.N d F.T F.a F.R F.A₀)

def bridgeRate (F : PriceData) (d : ℝ) := bridge F.N d F.R F.a F.T

lemma price_bridge (c : Scheme bg h₀ p q x d) (a : Ready P ch Mp C₀ p l (pad q v) t₀)
    (s : Restore.Equipped bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (o : Orientation q) (li : P.light) (g : lost q j₁)
    (sp : v j₁ ∉ P.speedBad (physicalEdge P q j₁))
    (h : F = priceData A bg ch P.P.a.a) (Q : Trial A)
    (eq : cell (rad H d) z₂ = cell (rad H d) (actual o v P j₁)) :
    F.ordinary (bonus Q (physicalEdge P q j₁)) (v j₁,actual o v P j₁) ≤
      bridgePrice F (capD A) d * bridgeRate F d (v j₁,z₂) := by
  have sh := Trial_price_sound a.toPrefixOK m
  let j := (v j₁,actual o v P j₁)
  have hv : ‖z₂-castPin (v j₁) (pre j).2‖ ≤ 2*boxScaleP0 P.N d := by
    rw [box_eq P.nn]
    have w : castPin (v j₁) (pre j).2 = actual o v P j₁ := by
      simp [j,actual,Restore.segment,pre_cast]
    rw [w]
    exact cell_near (Real.rpow_pos_of_pos P.nn _) eq
  have k := slow_mark c.toFrame a s m o li j₁ sp
  have r := k.bridge_cost le_rfl A.D.B.hT P.P.a.back ch.hA (span_small c.band).1.le
    (lost_floor c a s m o g) (box_small P.one c.band).2 hv
  have b := profile_fee Q (physicalEdge P q j₁)
  rw [h,bridgePrice,mul_assoc]
  exact (rate_comparison sh (capD_pos A).le (D:=bonus Q (physicalEdge P q j₁))
    (fun t ht => ⟨b.nn t ht,bonus_upper Q _ _ ht⟩) j).trans (mul_le_mul_right r _)

lemma bridge_control (h : F.Sound) (b : Restore.Band bg d) :
    Control F.a F.T (F.R+4)
      (FreePin.Z 1 (F.R+4) * refCost F.a F.T (F.R+4)) (FreePin.Z 1 (F.R+4))
      (volume.withDensity (bridgeRate F d)) :=
  control_bridge h.n h.radius (box_small (SoundN h) b).1 h.back h.short

end
end NewtonI.Tree

