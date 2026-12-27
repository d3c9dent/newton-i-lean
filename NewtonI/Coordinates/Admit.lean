import NewtonI.Coordinates.Paper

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
open Trial Pins
variable {D : Full A.n} {a f : ℕ → ℝ}

lemma PrefixOK.chosen (ok : PrefixOK P ch C₀) (s : Tuned bg ch Mp C₀ A.n)
    (hh : H ∈ underlying (Good P bg h ch.c ch.B D f)) : Chosen P ch C₀ H := by
  obtain ⟨J,x,e⟩ := exists_witness_stamp hh
  obtain ⟨j,pos⟩ := P.witness_chosen (ranks bg err h) x
  exact ⟨ok, ⟨ok.rankOK,J,e,pos,j.2.1,j.2.2.1,j.2.2.2.1⟩,
    J,e,s.base.boundary rfl P J D f pos j⟩

def labels (P : Trial A) (bg : Background) (p : PinLedger.Plan H) : FixedLabels p :=
  ⟨(remaining p).filter fun e => P.G.angle (pinParam bg p.i) (edgeOf P H e),
    fun e => cellLabel P (embedEdge H e)⟩

lemma labels_spec (P : Trial A) (bg : Background) (p : PinLedger.Plan H) :
    Records P bg p (labels P bg p) :=
  ⟨fun e m => by simp [labels,m], fun _ _ => rfl⟩

def InWindow (P : Trial A) (hs : P.Stopped) (bg : Background) (B : ℝ)
    (p : PinLedger.Plan H) (pr : P.Prescribed Mp) (u : PairId A.n → ℝ) : Prop :=
  let Q := P.goodQ bg pr (p.iq P)
  let windows := admissible H A.T P.P.sample B (clockBudget bg Mp) (pairException P (d2 bg))
  u ∈ windows Q ∨ ∃ e, ∃ hd : P.deep (P.label e),
    u ∈ windows (fun f => if f = e then P.traverse hs hd else Q f)

lemma admit_ready (a : Chosen P ch C₀ H) (s : Tuned bg ch Mp C₀ A.n)
    (m : Matches bg A A.n) (r : Script P bg p l)
    (test : P.G.Tests (pinParam bg p.i)) (pr : P.Prescribed Mp)
    (window : InWindow P a.stop bg ch.B p pr u)
    (root : ∀ v, p.z v = v → t₀ v ∈ Icc 0 P.P.s) :
    Ready P ch Mp C₀ p l u t₀ ∧ Records P bg p (labels P bg p) := by
  refine ⟨⟨a,r.play,test,?_,?_,root⟩,labels_spec P bg p⟩
  · rcases window with ht | ⟨e,hd,ht⟩
    · exact read_time a.stop pr r.valid ht
    exact read_traverse a.stop pr r.valid (a.facts s m _ r.valid.1) hd ht
  have tr : Pins.Tracks H A.T u (baseTrack bg Mp ch.B) := by
    rcases window with ht | ⟨e,hd,ht⟩ <;> exact ht.2.2
  exact fun k f inj path => (tr k f inj path).trans
    (mul_le_mul_of_nonneg_right (track_le bg Mp ch.B ch.hB) A.D.B.hT.le)

/-- Pick the discrete information once per underlying graph. Both time
laws are then available with that same replay, on every admissible list. -/
theorem pin_coordinates (ok : PrefixOK P ch C₀) (s : Tuned bg ch Mp C₀ A.n)
    (m : Matches bg A A.n) (safe : P.pinCycles bg)
    (tests : ∀ i ≤ (Gcut bg), P.G.Tests (pinParam bg i))
    (cases : P.Cases (ranks bg err h) ch.c ch.B (alpha bg) (k1 bg err) D a f) :
    ∃ book : PinLedger.Book A.n, PinLedger.Pays P ok.stop bg h ch.c ch.B D a f Mp book ∧
      ∀ H ∈ underlying (Good P bg h ch.c ch.B D f),
        let p := book H
        ∃ (l : List (Replay.Move H.verts)) (v : FixedLabels p),
          Script P bg p l ∧ ∀ (pr : P.Prescribed Mp) u t₀,
            InWindow P ok.stop bg ch.B p pr u → (∀ i, p.z i = i → t₀ i ∈ Icc 0 P.P.s) →
            Ready P ch Mp C₀ p l u t₀ ∧ Records P bg p v := by
  obtain ⟨⟨book,valid⟩,pay⟩ := (s.times rfl m P ok.choice).2 ok.rankOK ok.stop
    (ok.word ok s m).tl safe D a f cases
  refine ⟨book,pay book (fun H u => (valid H u).1),?_⟩
  intro H hm p
  obtain ⟨l,r⟩ := script_exists (valid H hm)
  exact ⟨l,labels P bg p,r,fun pr _ _ w root =>
    admit_ready (ok.chosen s hm) s m r (tests _ r.valid.1) pr w root⟩

end
end NewtonI.Coordinates


