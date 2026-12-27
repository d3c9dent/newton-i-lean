import NewtonI.Plain.Invoices
import CoulombR3.Section3.PlainDecay
import CoulombR3.Section3.StopTerminal

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Plain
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

open scoped NewtonI.Descent
variable {t : Entry bg h₀ g H} {d : Badge A t} {D₀ : Full A.n} {f₀ : ℕ → ℝ}
variable {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ}
open Coarse
variable {J : ℝ≥0∞}

def hit (X : Sample A.n → Trial A) (ch : FixedChoice bg err h₀) (g : ℕ) :=
  {y | g ≤ (ranks bg err h₀).r ∧ (X y).rankTight (ranks bg err h₀) ch.c ch.B g}

def crossing (X : Sample A.n → Trial A) (ch : FixedChoice bg err h₀) :=
  {y | ¬(X y).rankClear (ranks bg err h₀) ch.c ch.B}

lemma markov (w : Venue X E ch Mp C₀ C a) (g : ℕ) :
    (priorLaw A).restrict E (hit X ch g) ≤
      (∑ t, runBill X E ch Mp g t) / ENNReal.ofReal (limitAt bg err A.n g) := by
  obtain ⟨_,r⟩ := w.read
  have m (t : Tickets (scaleRange bg h₀) g A.n) : Measurable (fun y => bill (X y) ch Mp g t) :=
    Finset.measurable_sum _ fun d _ => invoiceB r ch Mp ⊥ (floorAt bg A.n h₀) t.2 d
  have u : Measurable (fun y => ∑ t, bill (X y) ch Mp g t) :=
    Finset.measurable_sum _ fun t _ => m t
  have p : 0 < (A.n:ℝ) := by linarith only [w.allow.ge]
  have h : 0 < limitAt bg err A.n g := by unfold limitAt; positivity
  refine (measure_mono_ae ?_).trans
    ((meas_ge_le_lintegral_div u.aemeasurable (ENNReal.ofReal_pos.mpr h).ne'
      ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right ?_ _))
  · filter_upwards [ae_restrict_mem w.meas] with y hy
    intro k
    exact retain (w.prior y hy) w.tuned w.matched k.1 k.2
  rw [lintegral_finsetSum _ (fun _ _ => m _)]
  exact le_rfl

lemma bounded_ranks (ch : FixedChoice bg err h₀) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family}, A.n = n →
    ∀ (P : Trial A), P.rankControl (ranks bg err h₀) ch.c ch.B →
      ¬P.rankClear (ranks bg err h₀) ch.c ch.B →
      ∃ g < 5*Kstar bg, g ≤ (ranks bg err h₀).r ∧ P.rankTight (ranks bg err h₀) ch.c ch.B g := by
  let k := ranks bg err h₀
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (CoulombR3.Section3.Stop.terminal_five k.r)]
    with n t
  intro A e P r h
  subst n
  unfold rankClear at h
  push Not at h
  obtain ⟨g,j,u⟩ := h
  refine ⟨g,lt_of_not_ge ?_,j,le_antisymm (r g j) u⟩
  intro l
  have b : 0 < ch.B := zero_lt_one.trans_le ch.hB
  exact (t (G:=Complete A.n) (P.marked k.ν) (zero_lt_one.trans_le (P.cap_ge k)) ch.hc ch.hc1
    b P.eventW (fun e => (P.event_pos e).le) P.partW P.part_nn k.K k.hk (l.trans j)
    k.δ r g l j).not_ge u

lemma rank_estimate (F : NewtonBackground) (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ a : ℝ)
    (hg : g < 5*Kstar bg) :
    ∃ L : ℝ, 0 < L ∧ ∀ {A : Cover.Family}, A.D.B = F →
      ∀ (X : Sample A.n → Trial A) E C, Venue X E ch Mp C₀ C a →
        (priorLaw A).restrict E (hit X ch g) ≤ ENNReal.ofReal (L * (A.n:ℝ)^(-slope bg err)) := by
  obtain ⟨J,f⟩ := quote F ch Mp C₀ a
  obtain ⟨L,p,h⟩ := ticket_sum (scaleRange bg h₀) (price_finite f).1 (win bg err g) 2
    (allowanceU bg Mp ch.B) (show 0 < dRank bg err/4 by have := ch.hRank; positivity)
  refine ⟨2*L,by positivity,?_⟩
  intro A e X E C w
  subst F
  have m := w.allow.ge
  have k := h A.n (blockCount A.n) g (Nat.cast_pos.mp (show 0 < (A.n:ℝ) by linarith))
    (one_le_blockCount m) _ (w.valid f g)
  exact (markov w g).trans ((ENNReal.div_le_div_right k _).trans
    (quotient_le p.le (by linarith : 1 ≤ (A.n:ℝ)) (net_margin bg h₀ hg)))

end
end NewtonI.Plain
