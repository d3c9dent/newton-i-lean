import NewtonI.Tree.Velocity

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

def lowerR (N δ : ℝ) := (N*N^δ)⁻¹

lemma lowerR_pos {N δ : ℝ} (h : 0 < N) : 0 < lowerR N δ := by unfold lowerR; positivity

lemma inv_depth {n p q a : ℝ} (hn : 0 < n) (hp : 0 < p) (hq : 0 < q)
    (h1 : q ≤ 1) (d : (n*p*q^2)⁻¹ ≤ a) : p⁻¹ ≤ n*a := by
  have g := mul_le_mul_of_nonneg_left d hn.le
  calc
    _ ≤ p⁻¹ * (q^2)⁻¹ := le_mul_of_one_le_right (by positivity)
      (one_le_inv₀ (by positivity) |>.2 (pow_le_one₀ hq.le h1))
    _ = n * (n*p*q^2)⁻¹ := by field_simp
    _ ≤ _ := g

lemma radius_floor (s : P.Stopped) (a : P.traceSize) (e : Edge A.n) (ht : t ∈ P.P.J) :
    lowerR P.N P.q.df ≤ (P.G.path e).r t := by
  have h := P.L.hlam_lt
  norm_num at h
  have hz := P.q.hf
  have hr := (P.G.path e).rad t ht
  apply inv_le_comm₀ (by have := P.nn; positivity) hr |>.mpr
  change P.invR e t ≤ P.N * P.N ^ P.q.df
  by_cases i : P.G.isolated P.L e
  · by_cases b : P.P.tiny e
    · have ht₀ : P.N^(-(1:ℝ)/3) ≤ (P.G.path e).r t * A.b^20 := (P.binary_track s b).lower t ht
      have hb := P.b_lam (k:=20) (by decide)
      have hs := Real.rpow_pos_of_pos P.nn (-(1:ℝ)/3)
      change ((P.G.path e).r t)⁻¹ ≤ _
      have hm : ((P.G.path e).r t)⁻¹ ≤ P.N^P.L.lam / (P.N^(-(1:ℝ)/3)) := by
        rw [inv_le_iff_one_le_mul₀ hr,mul_comm,← mul_div_assoc,le_div_iff₀ hs,one_mul]
        exact ht₀.trans (mul_le_mul_of_nonneg_left hb hr.le)
      apply hm.trans
      rw [← Real.rpow_sub P.nn,mul_comm P.N,←Real.rpow_add_one P.nn.ne']
      exact Real.rpow_le_rpow_of_exponent_le P.one (by linarith)
    exact (inv_anti₀ (P.G.pp e) (P.G.minimal e _ ht)).trans
      (inv_depth P.nn (P.G.pp e) (P.G.QQ e) ((P.G.path e).scale_upper _ (P.G.path e).zero)
        (P.penetration s ⟨i,b⟩))
  apply (P.weak_inverse s a i ht).trans
  rw [mul_comm P.N,←Real.rpow_add_one P.nn.ne']
  exact Real.rpow_le_rpow_of_exponent_le P.one (by linarith)

lemma edge_rad (P : Trial A) (o : Orientation q) (j : Ed q) :
    ‖(pre (v j,actual o v P j)).2.1‖ =
      (P.G.path (physicalEdge P q j)).rHat (v j) := by
  rw [actual,Restore.segment,pre_cast]
  have e := Edge.orientation (o.ne j)
  change _ = ‖P.P.y (physicalEdge P q j).l (physicalEdge P q j).r (max (v j) 0)‖
  rw [physical_eq P o]
  rcases e with ⟨h,g⟩|⟨h,g⟩
  · rw [h,g]; rfl
  rw [h,g]; exact norm_sub_rev _ _

lemma edge_scale (P : Trial A) (o : Orientation q) (j : Ed q) :
    TreeVolume.scale P.N (pre (v j,actual o v P j)).2 =
      (P.G.path (physicalEdge P q j)).qHat (v j) := by
  rw [TreeVolume.scale,edge_rad,FreePin.q]
  have h := edge_speed (v:=v) P o j
  rw [show ‖(pre (v j,actual o v P j)).2.2‖ = _ from h]
  rw [←Real.sqrt_inv]
  rfl

lemma radius_up (a : PrefixOK P ch C₀) (m : Matches bg A A.n)
    (li : P.light) (e : Edge A.n) (ht : max t 0 ∈ P.P.J) :
    (P.G.path e).rHat t ≤ 2 * rangeX bg h₀ := by
  change ‖P.P.X e.l (max t 0) - P.P.X e.r (max t 0)‖ ≤ _
  rw [rangeX,←cvel_eq a m,←m.2.2.2.1,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (P.position a.stop li _ ht) (P.position a.stop li _ ht))

lemma edge_horizon (c : Frame p q) (a : Ready P ch Mp C₀ p l (pad q v) t₀) (j : Ed q) :
    v j ∈ edgeSupport P (physicalEdge P q j) := by
  have m := a.atTime.span (TreeVolume.label q j)
    (embed_mem_edgeSet (edgeSet_mono c.within j.property))
  rwa [pad_at] at m

end
end NewtonI.Tree

