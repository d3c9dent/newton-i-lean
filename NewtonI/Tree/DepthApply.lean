import NewtonI.Tree.DepthLaw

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
open scoped NewtonI.Descent
variable {R : Set (CoulombR3.Section2.Particles.State A.n × Times q)}
  {f : CoulombR3.Section2.Particles.State A.n × Times q → ℝ≥0∞}
  {g : TreeVolume.Config (Ed q) → ℝ≥0∞}
  {anchors : Times q → H.verts → ℝ} {K : ℝ≥0∞}
  {ρ : Ed q → RoughPin → ℝ≥0∞}
variable {σ : Ed q → RoughPin → ℝ≥0∞}
  {U : Sample A.n → Ed q → Signal} {Z : ℝ≥0∞}
open PriceData
variable {tag : Set (Ed q)} {a : ℝ} {F : PriceData} {i : Ed q}
  {π : Ed q → Price} {z' : Phases (Ed q) × PhasePoint}
variable {e : Edge A.n} {t : ℝ} {u₀ : Signal} {ν : Price}
  {k j₀ z : ℝ} {b : ℝ}
open NewtonI.Descent
variable {q₀ p₀ δ N m M : ℝ}

structure DepthBand (P : Trial A) (e : Edge A.n) (q₀ δ : ℝ) : Prop where
  passing : P.passing e
  above : P.N^(-(7:ℝ)/25) < P.G.Q e
  value : P.G.θ e = P.N^δ
  low : q₀/2 ≤ P.G.Q e
  high : P.G.Q e ≤ q₀
  positive : 0 ≤ δ

lemma DepthBand.deep (h : DepthBand P e q₀ δ) : P.deep e :=
  ⟨h.passing,h.value.symm ▸ Real.one_le_rpow P.one h.positive⟩

lemma DepthBand.range (h : DepthBand P e q₀ δ) :
    depthRadius P.N q₀ δ ≤ P.G.p e ∧ P.G.p e ≤ 4*depthRadius P.N q₀ δ :=
  sharp_range (inv_pos.mpr P.nn) (P.G.pp _) (P.G.QQ _) (Real.rpow_pos_of_pos P.nn _)
    (P.G.θ_eq _) h.low h.high h.value

lemma DepthBand.outside (h : DepthBand P e q₀ δ) (g : PrefixOK P ch C₀) :
    ¬ P.G.fuse P.L e := by
  have l : -(1/3:ℝ)+P.L.nu < -(7:ℝ)/25 := by
    rw [nu_eq g]; linarith [nu_short bg]
  exact fun b => h.above.not_ge (b.trans (Real.rpow_le_rpow_of_exponent_le P.one l.le))

lemma depth_hit (s : P.Stopped) (m : Matches bg A A.n)
    (a : DepthBand P (physicalEdge P q i) q₀ δ) (o : Orientation q)
    (h : v i ∈ P.traverse s a.deep) :
    (v i,actual o v P i) ∈ depthBox bg.T P.N q₀ δ (2*bg.M) := by
  let e := physicalEdge P q i
  have l := P.traverse_subset s a.deep h
  have t := P.traverse_time s a.deep h
  have p : 0 < depthRadius P.N q₀ δ :=
    distance_pos (inv_pos.mpr P.nn) ((P.G.QQ _).trans_le a.high) (Real.rpow_pos_of_pos P.nn _)
  have upper : P.G.p e ≤ 8*depthRadius P.N q₀ δ := a.range.2.trans
    (mul_le_mul_of_nonneg_right (by norm_num) p.le)
  have hm := Descent.hit s a.deep h m a.range.1 upper a.high
  refine ⟨⟨l.1,t.trans_eq m.2.1⟩,oriented_window o l.1 hm.1,?_⟩
  have he := edge_rad (v:=v) P o i
  simp only [pre,min_eq_right l.1,zero_smul,sub_zero,Weights.Pulse.rHat,max_eq_left l.1] at he
  change ‖(actual o v P i).1‖ ≤ _
  rw [he]
  exact (P.traverse_radius s a.deep h).trans (by linarith only [a.range.2])

lemma settles_depth (c : Scheme bg h₀ p q x d) (b : Ready P ch Mp C₀ p l (pad q v) t₀)
    (m : Matches bg A A.n) (o : Orientation q) (use : Set (Ed q))
    (a : DepthBand P (physicalEdge P q i) q₀ δ) (keep : i.val ∈ q.order.forest.edgeSet) :
    Settles (x:=x) o use v (lay p l q v t₀) (rad H d) P K i
      (depthPrice bg A.n q₀ δ) (newSignal P b.stop a.deep) := by
  have out : i.val ∉ q.order.R.edgeSet :=
    fun hi => a.outside b.toPrefixOK (paired_fuse c.toFrame b o hi)
  have no : ¬ lost q i := fun h => h keep
  refine ⟨?_,?_⟩
  · by_cases ht : v i ∈ P.traverse b.stop a.deep
    · have e : (v i,actual o v P i) ∈ depthBox bg.T A.n q₀ δ (2*bg.M) :=
        depth_hit b.stop m a o ht
      dsimp only [newSignal,depthPrice]
      rw [indicator_of_mem ht,indicator_of_mem e]
      apply le_trans _ (le_mul_of_one_le_left bot_le (toll_ge _))
      have p : 0 < depthRadius P.N q₀ δ :=
        distance_pos (inv_pos.mpr P.nn) ((P.G.QQ _).trans_le a.high) (Real.rpow_pos_of_pos P.nn _)
      exact (ENNReal.ofReal_le_ofReal (replacement_lower b.stop a.deep m p a.range.1)).trans_eq
        (lift_height P.nn)
    dsimp only [newSignal]
    rw [indicator_of_notMem ht]
    exact bot_le
  intro z hz
  rw [TreeVolume.charge,ite_eq_right no,mul_one,hz.kept i keep,pinData,
    ite_eq_right (fun w => out w.1)]
  exact le_rfl

end
end NewtonI.Tree
