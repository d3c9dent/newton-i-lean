import NewtonI.Singles.Zone

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Singles
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}
open Pair Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {t : Entry bg h₀ g H} {d : Badge A t} {h : Ed t.q} {u : Levels A.n}
  {x : TreeVolume.Times t.q} {Y : Type} [MeasurableSpace Y] {R : Y → Trial A} {q₀ : Settings}
def policy (P : Trial A) (bg : Physical.Background) (Mp : ℕ) (p : PinLedger.Plan H)
    (e : Edge A.n) (u : Levels A.n) (j : PairId A.n) : Set ℝ :=
  if u.isSome ∧ j = key e then Icc (beginAt P e) (P.G.τ e)
  else P.goodQ bg (emptyList P Mp) (p.iq P) j

def dates (P : Trial A) (bg : Physical.Background) (Mp : ℕ) (B : ℝ)
    (p : PinLedger.Plan H) (e : Edge A.n) (u : Levels A.n) :=
  Pins.admissible H A.T P.P.sample B (clockBudget bg Mp)
    (pairException P (d2 bg)) (policy P bg Mp p e u)

lemma policy_binary (P : Trial A) (bg : Physical.Background) (Mp : ℕ)
    (p : PinLedger.Plan H) (e : Edge A.n) :
    policy P bg Mp p e none = P.goodQ bg (emptyList P Mp) (p.iq P) := by
  funext j; simp [policy]

lemma policy_deep (s : P.Stopped) (d : P.deep e) (j : Fin (Weights.bins A.n))
    (bg : Physical.Background) (Mp : ℕ) (p : PinLedger.Plan H) :
    policy P bg Mp p e (some j) = fun k =>
      if k = key e then P.traverse s d else P.goodQ bg (emptyList P Mp) (p.iq P) k := by
  funext k
  simp [policy,Trial.traverse,begin_eq s d]

lemma at_dates (s : P.Stopped) (f : Hit P ch e u) (a : p.Valid bg P)
    (b : P.PinFacts bg p.i) {v : Pins.Times A.n} (r : v ∈ dates P bg Mp B p e u) :
    AtTime P bg H p v := by
  unfold dates at r
  cases u with
  | none =>
    rw [policy_binary] at r
    exact read_time s (emptyList P Mp) a r
  | some j =>
    have t : P.label (key e) = e := by simp only [Trial.label,edge_key]
    have d : P.deep (P.label (key e)) := t.symm ▸ DepthBand.deep f
    rw [policy_deep s (DepthBand.deep f)] at r
    apply read_traverse s (emptyList P Mp) a b d
    simpa only [Trial.traverse,← begin_eq s d,← begin_eq s (DepthBand.deep f),t] using r

lemma strong_at (s : P.Stopped) (f : Hit P ch e u) (a : P.PinFacts bg p.i)
    {v : Pins.Times A.n} (r : v ∈ dates P bg Mp B p e u) (sub : q.tree ≤ H.coe) :
    Coarse.Centered P bg (q:=q) (project q v) := by
  intro j w
  let y := TreeVolume.label q j
  have t := (r.1 y (mem_label sub j)).1
  unfold policy at t
  split at t
  next d =>
    have z : physicalEdge P q j = e := by
      change P.label y = _
      rw [d.2];simp only [Trial.label,edge_key]
    have hd : P.deep e := by
      cases u with
      | none => cases d.1
      | some k => exact DepthBand.deep f
    rw [begin_eq s hd] at t
    rw [z]
    have hk : 241 ≤ A.b ^ centrePow bg := by
      refine le_trans (show (241:ℝ) ≤ A.b by linarith only [a.base]) ?_
      exact le_self_pow₀ (by linarith only [a.base]) (by unfold centrePow; omega)
    exact P.traverse_centre s hd t hk
  next _ =>
    have b : P.strongCentreReq (emptyList P Mp) y := by
      have h := P.L.hlam_lt
      norm_num at h
      refine ⟨(P.proposition_local s).large _ ?_,?_,Or.inr (Or.inl w)⟩
      · exact (Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [h])).trans w.le
      exact (Real.rpow_le_rpow_of_exponent_le P.one (by norm_num)).trans w.le
    simp only [goodQ,ite_eq_left b] at t
    exact le_of_not_gt t.2

end
end NewtonI.Singles
