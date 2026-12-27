import NewtonI.Tree.EdgeRate
import NewtonI.Tree.Rough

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


variable {i i' : Fin A.n}

/-- The density of a missing chord is paid at its own clock, in either orientation. -/
lemma segment_speed (P : Trial A) (h : i ≠ i') :
    ‖(Restore.segment P i i' t).2‖ =
      ‖P.P.v (P.label s(i,i')).l (P.label s(i,i')).r (max t 0)‖ := by
  have e : P.label s(i,i') = Edge.make h := edge_pair _ h
  rw [e]
  rcases Edge.orientation h with ⟨f,g⟩|⟨f,g⟩
  · rw [f,g]; rfl
  rw [f,g]
  exact norm_sub_rev _ _

lemma segment_radius (P : Trial A) (h : i ≠ i') :
    ‖(pre (t,Restore.segment P i i' t)).2.1‖ = (P.G.path (P.label s(i,i'))).rHat t := by
  rw [Restore.segment,pre_cast]
  change _ = ‖P.P.y (P.label s(i,i')).l (P.label s(i,i')).r (max t 0)‖
  have e : P.label s(i,i') = Edge.make h := edge_pair _ h
  rw [e]
  rcases Edge.orientation h with ⟨f,g⟩|⟨f,g⟩
  · rw [f,g]; rfl
  rw [f,g]
  exact norm_sub_rev _ _

lemma segment_scale (P : Trial A) (h : i ≠ i') :
    TreeVolume.scale P.N (pre (t,Restore.segment P i i' t)).2 =
      (P.G.path (P.label s(i,i'))).qHat t := by
  rw [TreeVolume.scale,segment_radius P h,FreePin.q]
  rw [show ‖(pre (t,Restore.segment P i i' t)).2.2‖ = _ from segment_speed (t:=t) P h]
  rw [←Real.sqrt_inv]
  rfl

lemma segment_window (a : PrefixOK P ch C₀) (m : Matches bg A A.n) (r : P.traceSize)
    (li : P.light) (h : i ≠ i') (ht : max t 0 ∈ P.P.J) :
    (priceData A bg ch P.P.a.a).window (pre (t,Restore.segment P i i' t)).2 := by
  have g : (priceData A bg ch P.P.a.a).floorR = lowerR P.N P.q.df := by rw [a.choice];rfl
  rw [PriceData.window,g,segment_radius P h]
  have vel : ‖(pre (t,Restore.segment P i i' t)).2.2‖ ≤ A.b^2 := by
    change ‖P.P.V i (max t 0) - P.P.V i' (max t 0)‖ ≤ _
    refine (norm_sub_le _ _).trans ((add_le_add (P.speed_b a.stop li _ ht)
      (P.speed_b a.stop li _ ht)).trans ?_)
    linarith only [P.scale_cost r]
  exact ⟨radius_floor a.stop r _ ht,radius_up a m li _ ht,vel⟩

theorem chord_rate (a : PrefixOK P ch C₀)
    (m : Matches bg A A.n) (r : P.traceSize) (li : P.light) (h : i ≠ i')
    (ht : t ∈ edgeSupport P (P.label s(i,i')))
    (back : P.P.a.a = F.a) (data : F = priceData A bg ch F.a) :
    (actualSignal P (P.label s(i,i'))).rate t ≤ toll (t,Restore.segment P i i' t) *
      (ENNReal.ofReal P.N⁻¹ * F.ordinary (fun _ => capD A) (t,Restore.segment P i i' t)) := by
  let E := P.label s(i,i')
  let j : RoughPin := (t,Restore.segment P i i' t)
  let D : ℝ → ℝ := fun _ => capD A
  have pro (hp : 0 < t) : (P.G.extra E).B t ≤ D t := by
    have u : t ∈ Ioc 0 A.T := ⟨hp,ht.2.trans P.P.duration⟩
    have v := bonus_upper P E t u
    rw [bonus,indicator_of_mem u] at v
    dsimp [D]
    linarith only [v,bonus_nn P E t]
  have hF : F = priceData A bg ch P.P.a.a := by rw [back];exact data
  have z : F.Z = (P.G.path E).Z := by
    rw [hF,PriceData.Z]
    change ch.A₀*Real.log P.N = P.P.a.A₀*Real.log P.N
    rw [a.clock]
  have n : F.N = P.N := by rw [hF];rfl
  have bound : (P.G.extra E).Λ ≤ F.lift ‖j.2.2‖ :=
    hF.symm ▸ active_pay (u:=j.2.2) a r ht.2 (segment_speed P h)
  have rad : (P.G.path E).r (max (t) 0) = ‖(pre j).2.1‖ := (segment_radius P h).symm
  have scale : (P.G.path E).q (max (t) 0) = TreeVolume.scale F.N (pre j).2 := by
    rw [n]; exact (segment_scale P h).symm
  have win : F.window (pre j).2 := by rw [hF];exact segment_window a m r li h ⟨le_max_right ..,max_le ht.2 P.P.origin⟩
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
  have T : F.T = A.T := by rw [hF]; rfl
  have fit : F.inPos j := ⟨win,hp,T.symm ▸ ht.2.trans P.P.duration⟩
  exact rate_pos (j:=j) _ ⟨hp.le,ht.2⟩ T n z rad scale fit bound (pro hp)
end
end NewtonI.Tree

