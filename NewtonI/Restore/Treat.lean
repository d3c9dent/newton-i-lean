import NewtonI.Restore.Outside

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Restore
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
open Particles Physical Physical.Trial
variable {A : Cover.Family} {P Q : Trial A}
  {s t r y z Z Y d u₀ : ℝ} {i j k : Fin A.n}

open CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open Sync Reduction.Blocks
variable {bg : Background} {err C₀ : ℝ} {h : 0 < err} {ch : FixedChoice bg err h}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y' : H.verts} {D : ℝ}
variable {R₁ : Inputs P Q d D}
open Replay
namespace LocalData
variable (c : LocalData P Q bg p l u d D Y)
include c

lemma endpoints (w : PairOrAngle P bg p x y') :
    let e := P.label s(x.val,y'.val)
    Partial P Q e.l e.r (firstFee P.q.K D) ∧ Partial P Q e.r e.l (firstFee P.q.K D) := by
  have ne : x.val ≠ y'.val := by
    rcases w with m|m
    · exact fun a => m.ne (Subtype.ext a)
    have a := (Finset.mem_sdiff.mp (Finset.mem_filter.mp m).1).1
    have h : p.U.Adj x y' := edges_iff.mp a
    exact fun a => h.ne (Subtype.ext a)
  have b := c.spot w
  have a := c.single x.property ne b
  have d := c.single y'.property ne.symm (by rw [Spot,Sym2.eq_swap]; exact b)
  dsimp only
  rcases located P ne with m|m
  · rw [m.1,m.2]
    exact ⟨a,d⟩
  rw [m.1,m.2]
  exact ⟨d,a⟩

lemma slow (m : p.M.Adj x y') :
    Small P Q x.val y'.val (pairCost bg P (firstFee P.q.K D) Y (pinLevels bg (p.i+1))) := by
  have e : x.val ≠ y'.val := fun a => m.ne (Subtype.ext a)
  have b := ends e H.verts x.property y'.property c.held
  obtain ⟨l,r⟩ := c.endpoints (x:=x) (y':=y') (.inl m)
  obtain ⟨t,ht,hz⟩ := c.joint x y' m
  rw [← read_rel P Q e] at hz
  have i := c.smallP _ _ m
  have j := c.smallQ _ _ m
  apply from_edge e
  apply paired c.charge (pinLevels_pos bg _).le i j _ b ht hz l r c.rows.fee
  rcases c.cells _ _ m with ⟨w,z⟩|w
  · exact .inl ⟨⟨P.G.fuse_iso P.L (P.sizes i.stop) i.stop.tests i.listed,w⟩,
      ⟨Q.G.fuse_iso Q.L (Q.sizes j.stop) j.stop.tests j.listed,z⟩⟩
  exact .inr w

lemma matched (m : s(x,y') ∈ angularSet P bg p (remaining p)) :
    Small P Q x.val y'.val (angleCost A.H (firstFee P.q.K D) Y
      (P.N^(-pinLevels bg p.i)) (loadPrice bg A.b)) := by
  have l := linked (weld (c.left.basis (u:=u) (t₀:=fun _ => 0)))
  have r := (matched_forest l (twin P Q) c.est c.agree c.left.valid c.right.valid
    c.a c.b c.f c.g c.rows.p c.rows.q x y' m).1
  have e : x.val ≠ y'.val := fun a => r.ne (Subtype.ext a)
  have b := ends e H.verts x.property y'.property c.held
  obtain ⟨k,j⟩ := c.endpoints (x:=x) (y':=y') (.inr m)
  obtain ⟨u',v'⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp m).1
  obtain ⟨s₁,z⟩ := c.pin _ _ (edges_iff.mp u') (fun m => v' (edges_iff.mpr m))
  rw [← read_rel P Q e] at z
  apply from_edge e
  exact angle (C:=loadPrice bg A.b) (v:=pinLevels bg p.i) s₁ b z k j c.rows.fee
    (pow_nonneg A.bp.le _) r.two r.total r.tail
end LocalData

end
end NewtonI.Restore
