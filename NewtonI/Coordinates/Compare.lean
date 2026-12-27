import NewtonI.Coordinates.Finish

open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

open SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
variable {bg : Background} {err C₀ : ℝ} {h : 0 < err} {ch : FixedChoice bg err h}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}

structure Ready (P : Trial A) (ch : FixedChoice bg err h) (Mp : ℕ) (C₀ : ℝ)
    (p : PinLedger.Plan H) (l : List (Replay.Move H.verts))
    (u : PairId A.n → ℝ) (t₀ : H.verts → ℝ) : Prop extends Chosen P ch C₀ H where
  script : Playback P bg p l
  tests : P.G.Tests (pinParam bg p.i)
  atTime : AtTime P bg H p u
  tracks : Pins.Tracks H A.T u (trackCost bg Mp ch.B)
  start : ∀ v, p.z v = v → t₀ v ∈ Icc 0 P.P.s

lemma Ready.fits (a : Ready P ch Mp C₀ p l u t₀) (b : Ready Q ch Mp C₀ p l u t₀) :
    (gaugeAt p l u t₀).Fits (P.commonTime Q) :=
  a.script.fit (twin P Q) (cap_common a.atTime b.atTime)
    (fun v z => le_min (a.start v z).2 (b.start v z).2)

lemma Ready.est (a : Ready P ch Mp C₀ p l u t₀) (b : Ready Q ch Mp C₀ p l u t₀)
    (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n) :
    Estimates P Q bg p u :=
  s.moments rfl m P Q a.choice b.choice (a.word b.toPrefixOK s m)
    H p a.script.valid b.script.valid a.tests b.tests u a.atTime b.atTime

lemma Ready.prepared (a : Ready P ch Mp C₀ p l u t₀) (b : Ready Q ch Mp C₀ p l u t₀)
    (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (cells : Cells P Q p) :
    Ordered (twin P Q) H.verts (gaugeAt p l u t₀) (reinstated p)
      (response bg p.i P.N) (gate bg + l.length*(gate bg)) := by
  have fit := a.fits b
  have g := chosen_grid s m a.toChosen b.toChosen a.script b.script cells fit a.tracks
  have count := pair_limit a.script.valid a.selected (ranks_g bg err h) le_rfl
  have bd := s.num.2.2 p.i a.script.valid.1
  have eq : P.L = testParams bg := by rw [Trial.L,a.choice]; rfl
  rw [← eq] at bd
  have rail := a.script.rails (a.est b s m) fit bd
  exact reinsert a.script b.script rail g count (eps_pos bg h).le s.tight.reserve

theorem compare_selected (a : Ready P ch Mp C₀ p l u t₀) (b : Ready Q ch Mp C₀ p l u t₀)
    (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (same : ∀ i, i ∉ H.verts → P.P.x i = Q.P.x i)
    (cells : Cells P Q p) (angles : SameAngles P Q bg p (remaining p)) :
    1/2 ≤ |((gaugeAt p l u t₀).matrix (twin P Q).ha (twin P Q).whole).det| := by
  have x := a.prepared b s m cells
  obtain ⟨fb⟩ := (control_both s m a.toPrefixOK b.toPrefixOK same).1 a.toChosen b.toChosen
  have w := linked (weld (p:=p) (a.script.basis (u:=u) (t₀:=t₀)))
  have cnt : ((remaining p).card:ℝ) ≤ 100 * ch.c * Real.log P.N :=
    (Nat.cast_le.mpr (Finset.card_le_card w.mem)).trans (card_limit a.selected ch.hc)
  have f := a.facts s m p.i a.script.valid.1
  have f' := b.facts s m p.i b.script.valid.1
  obtain ⟨G,g,r⟩ := a.boundary
  obtain ⟨G',g',r'⟩ := b.boundary
  have sp := split a.script.valid
  have r0 : 0 ≤ backflow P bg := Real.rpow_nonneg P.nn.le _
  have cost := selected_costs w (twin P Q) (a.est b s m) angles a.script.valid b.script.valid
    a.atTime b.atTime f f' a.stop b.stop (alpha_pos bg) ch.hEpsZeta
    g g' r r' (a.fits b) r0 sp.1 sp.2 cnt
  exact install_det cost (a.fits b) fb (final_slot a.toPrefixOK s f) x (sum_gate a.script)

end
end NewtonI.Coordinates

