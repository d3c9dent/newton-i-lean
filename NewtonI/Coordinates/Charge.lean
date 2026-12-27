import NewtonI.Coordinates.Place
import NewtonI.Pins.Estimates
import CoulombR3.Section3.CoordinatesDelay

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

open SimpleGraph Sync Reduction.Blocks PinMoment
variable {T : Twin P Q} {Y X δ σ ρ r : ℝ} {H : Full A.n}
  {D : Orbit.Path (P.commonTime Q) (Op (CoulombR3.Section2.Particles.State A.n))}
  {L : Layout H.verts} {F R : SimpleGraph H.verts} {d : H.verts → ℕ}
  {e : Sym2 H.verts} {E J Z S₀ : Finset (Sym2 H.verts)}
open Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Forest
variable {bg : Background} {p : PinLedger.Plan H} {u : PairId A.n → ℝ}
  {a b c B α ε m : ℝ} {k : Trial.Ranks}
namespace Twin
lemma distinct {i j : H.verts} (h : embedEdge H s(i,j) ∈ H.edgeSet) : i.val ≠ j.val :=
  (show (⊤ : SimpleGraph (Fin A.n)).Adj i j from H.edgeSet_subset h).ne

lemma weak (y : L.Bound T.ha D Y) (m : embedEdge H e ∈ H.edgeSet) {R : ℝ}
    (z : mass P Q (embedEdge H e) ≤ R) :
    L.Cost T.ha D (T.term e) 0 (4*R) Y := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [T.term_mk]
    exact y.weak _ _ (T.dominates _ _ (distinct m)) z

def Calm (L : Layout H.verts) (h : 0 ≤ P.commonTime Q)
    (D : Orbit.Path (P.commonTime Q) (Op (CoulombR3.Section2.Particles.State A.n)))
    (e : Sym2 H.verts) := ∀ i j, s(i,j) = e → L.Silent h D i j

lemma ordinary {i j : ℕ} (est : RemovedEstimate P Q bg i j)
    (mem : embedEdge H e ∈ H.edgeSet)
    (h : P.eventW (embedEdge H e) ≤ P.N^(pinB bg i j))
    (h' : Q.eventW (embedEdge H e) ≤ Q.N^(pinB bg i j))
    (quiet : Calm L T.ha D e) (d : Dynamic D) (old : L.Bound T.ha D X)
    (fit : L.Fits (P.commonTime Q)) (reg : (L.matrix T.ha D).det ≠ 0)
    {r : ℝ} (hr : |r| ≤ 1) (ok : (L.matrix T.ha (CoulombR3.Section3.Coordinates.stage D (boost (T.term e)) r)).det ≠ 0)
    (y : L.Bound T.ha (CoulombR3.Section3.Coordinates.stage D (boost (T.term e)) r) Y) :
    L.Cost T.ha (CoulombR3.Section3.Coordinates.stage D (boost (T.term e)) r) (T.term e)
      (prior 2 (pinB bg i j) X P.N) (CoulombR3.Section3.Coordinates.delay 2 (pinB bg i j) X (P.L.chi/5) P.N) Y := by
  obtain ⟨k₀,q⟩ := (est _).2.1 h h'
  have p₀ := Real.rpow_pos_of_pos P.nn (-(P.L.chi/5))
  rw [← P.chosen_center Q,show -P.L.chi / 5 = -(P.L.chi/5) by ring] at q
  have m₀ := q.trans (show P.N^(-(P.L.chi/5)) ≤ 2*P.N^(-(P.L.chi/5)) by linarith)
  unfold prior CoulombR3.Section3.Coordinates.delay
  rw [show (4:ℝ)*2 = 8 by norm_num]
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [T.term_mk] at y ok ⊢
    exact Layout.ordinary_bill (quiet i j rfl) d old fit reg hr ok y (T.dominates _ _ (distinct mem))
      k₀ (c:=P.τ₀ Q _) m₀ (by positivity)

theorem chord {i : ℕ} (est : ChordEstimate P Q bg p u i) {C : Finset (Sym2 H.verts)}
    (c : SyncPin.Chord P H C e (pinA bg p.i i)) (c' : SyncPin.Chord Q H C e (pinA bg p.i i))
    (sz : C.card ≤ (pinLimits bg).k) (sub : C.erase e ⊆ p.paths)
    (l : ∀ x y, s(x,y) ∈ C.erase e → s(x,y) ∉ p.M.edgeSet → L.Link x y (clock H u s(x,y)))
    (fit : L.Fits (P.commonTime Q)) (reg : (L.matrix T.ha D).det ≠ 0) (d : Dynamic D)
    (y : L.Bound T.ha D Y) :
    L.Cost T.ha D (T.term e) 0 (4*P.N^(-3*pinA bg p.i i/2)) Y := by
  obtain ⟨np,z⟩ := est C e c c' sz sub
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [T.term_mk]
    exact Layout.LoopBill c.loop c.mem (τ:=clock H u)
      (fun x y h => l _ _ h (np _ h)) fit reg d y (T.dominates _ _ (distinct (c.inside c.mem))) z
end Twin

end
end NewtonI.Coordinates

