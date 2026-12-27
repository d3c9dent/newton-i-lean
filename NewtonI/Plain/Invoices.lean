import NewtonI.Plain.Table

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

structure Venue (X : Sample A.n → Trial A) (E : Set (Sample A.n))
    (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ C a : ℝ) : Prop extends Population X E ch Mp C₀ C a where
  cal : Calibrated ch Mp C₀ a A.n
  stage : ∃ S : VP.NewtonSolution a bg.T, A.D.B = S.base ∧ Nonempty (Installed ch C₀ S A.n)
  allow : Allow ch a A.n
  scale : A.b = (qChoice bg err h₀).b A.n

lemma Model.size {Z : Set (TreeVolume.Config (Ed t.q))} (u : Model ch Mp C₀ C a δ t d Q Z) :
    Fintype.card H.verts ≤ 101*blockCount A.n := by
  obtain ⟨_,_,r⟩ := u.price.atTime
  have a := card_limit r.selected ch.hc
  rw [CoulombR3.Section3.Coordinates.edge_count] at a
  have h : 3 ≤ (A.n:ℝ) := Q.P.sample
  have c := mul_le_mul_of_nonneg_right ch.hc1 (log_pos_of_three_le h).le
  have y : Real.log A.n ≤ blockCount A.n := Nat.le_ceil _
  have z : (1:ℝ) ≤ blockCount A.n := by exact_mod_cast one_le_blockCount h
  change (H.edgeSet.ncard:ℝ) ≤ 100*ch.c*Real.log A.n at a
  have l : H.edgeSet.ncard + 1 ≤ 101*blockCount A.n := by
    have : (H.edgeSet.ncard:ℝ) + 1 ≤ 101*blockCount A.n := by linarith only [c,y,z,a]
    exact_mod_cast this
  have := edge_v t
  have g := size_split t.span t.tree
  omega

def runBill (X : Sample A.n → Trial A) (E : Set (Sample A.n)) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (g : ℕ) (t : Tickets (scaleRange bg h₀) g A.n) :=
  ∫⁻ y in E, bill (X y) ch Mp g t ∂priorLaw A

variable (w : Venue X E ch Mp C₀ C a)
include w

lemma Venue.invoices (f : Quote A.D.B ch Mp C₀ a J) (t : Entry bg h₀ g H) (d : Badge A t) :
    amount X E ch Mp ⊥ (floorAt bg A.n h₀) t d ≤
      debit A ch Mp C₀ a (2*lam bg) t (marginal ch Mp J t) ∧
    (Fintype.card H.verts ≤ 101*blockCount A.n ∨
      amount X E ch Mp ⊥ (floorAt bg A.n h₀) t d ≤ 0) := by
  have band : Restore.Band bg (2*lam bg) :=
    ⟨by linarith only [Restore.bPlus_small bg,lam_pos bg],le_rfl⟩
  rcases w.picture w.cal band ⊥ (floorAt bg A.n h₀) t d with h|⟨Q,v,Z,h,_,p,m,k,l⟩
  · exact ⟨h.trans bot_le,.inr h⟩
  have u : Model ch Mp C₀ C a (2*lam bg) t d Q Z :=
    ⟨w.cal,w.matched,band,w.stage,p,m,k,v,h⟩
  exact ⟨l.trans (debit_mono t (u.spend f)),.inl u.size⟩

lemma Venue.valid (f : Quote A.D.B ch Mp C₀ a J) (g : ℕ) :
    ValidCost (basePrice J).toReal (win bg err g) 2 (allowanceU bg Mp ch.B) (blockCount A.n)
      (runBill X E ch Mp g) := by
  obtain ⟨_,r⟩ := w.read
  rintro ⟨H,t⟩
  have e : runBill X E ch Mp g ⟨H,t⟩ =
      ∑ d : Badge A t, amount X E ch Mp ⊥ (floorAt bg A.n h₀) t d :=
    lintegral_finsetSum _ (fun d _ => invoiceB r ch Mp ⊥ (floorAt bg A.n h₀) t d)
  rw [e]
  by_cases s : Fintype.card H.verts ≤ 101 * blockCount A.n
  · have band : Restore.Band bg (2*lam bg) :=
      ⟨by linarith only [Restore.bPlus_small bg,lam_pos bg],le_rfl⟩
    have u := table w.allow w.matched w.scale f t band s
    rw [← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const] at u
    exact (Finset.sum_le_sum (fun d _ => (w.invoices f t d).1)).trans u
  calc
    _ ≤ ∑ _d : Badge A t, (0:ℝ≥0∞) := Finset.sum_le_sum (fun d _ => (w.invoices f t d).2.resolve_left s)
    _ ≤ _ := by simp

end
end NewtonI.Plain

