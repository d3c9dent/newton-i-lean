import NewtonI.Seed.Probability

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Seed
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
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

/-- Specify a charge on the entire array. This also admits the local,
conditional argument after projection to the internal edges. -/
def Whole (X : Sample A.n → Trial A) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (C₀ C a : ℝ) (t : Pass bg h₀ H) (d : Badge A t) (r : Bid A t.q) :=
  ∃ (tm : Timer t) (L : Inside t → ℝ≥0∞), Measurable L ∧ Major ch Mp C₀ C a t d r tm L ∧
    ∀ {J₀}, Quote A.D.B ch Mp C₀ a J₀ → ∀ Q v, Window Q ch Mp t d v → Stop.Usable Q ch C₀ C →
     ∀ Z, Model ch Mp C₀ C a t d r tm Q Z →
      (∀ z ∈ Z, ∃ P, X P.P.x = P ∧ Picture P ch Mp C₀ C a t d r tm z) →
       integrate (Tree.laws (fees Q ch a t)) (Z.indicator (clip t L ∘ focus t.J)) ≤
        marginal ch Mp J₀ t

lemma PricedOn.whole (h : PricedOn X ch Mp C₀ C a t d r) : Whole X ch Mp C₀ C a t d r := by
  obtain ⟨tm,L,m,bd,k⟩ := h
  refine ⟨tm,L,m,bd,?_⟩
  intro J f Q v h z Z u j
  obtain ⟨S,ms,sub,eq⟩ := u.visible L
  rw [eq]
  refine u.both f (m.indicator ms) (k _ _ h z u.price S ms ?_)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := sub hy
  obtain ⟨P,e,i⟩ := j x hx
  exact ⟨P,x,e,i,rfl⟩

variable (w : Venue X E ch Mp C₀ C a) (b₀ : Stop.Known X (qChoice bg err h₀) σ)
include w b₀

lemma whole_invoice (f : Quote A.D.B ch Mp C₀ a J₀) (cost : Whole X ch Mp C₀ C a t d r) :
    spend X E ch Mp t d (protect b₀ t r) ≤ debit A ch Mp C₀ a t (marginal ch Mp J₀ t) ∧
    (Fintype.card H.verts ≤ 101*blockCount A.n ∨ spend X E ch Mp t d (protect b₀ t r) ≤ 0) := by
  obtain ⟨tm,L,m,bd,k⟩ := cost
  have guard : ∀ y v, y ∈ E → (y,v) ∈ (protect b₀ t r).gate → Guard (X y) t :=
    fun _ _ _ h => h.1
  rcases picture w.toPopulation w.cal guard (F:=clip t L) (m.min measurable_const)
      (major_clip b₀ bd) with h|⟨Q,v,Z,h,z,p,mz,j,l⟩
  · exact ⟨h.trans bot_le,.inr h⟩
  have read : ∀ z ∈ Z, ∃ P, X P.P.x = P ∧ Picture P ch Mp C₀ C a t d r tm z := by
    intro a b
    obtain ⟨P,e,i⟩ := j a b
    exact ⟨P,e,i.guard,i.us,i.reg,i.gate.2,i.seen,i.fan⟩
  have u : Model ch Mp C₀ C a t d r tm Q Z :=
    ⟨w.cal,w.matched,w.stage,p,mz,fun _ e => (read _ e).imp fun _ a => a.2,fun _ h => False.elim h,v,h⟩
  exact ⟨l.trans (debit_mono t (k f Q v h z Z u read)),.inl u.size⟩

lemma whole_cost (al : SeedAllow ch a A.n) (f : Quote A.D.B ch Mp C₀ a J₀)
    (cost : ∀ d, Whole X ch Mp C₀ C a t d r) :
    (∫⁻ y, debitSum b₀ E ch Mp t r y ∂priorLaw A) ≤
      ENNReal.ofReal (Specification.entryFee (basePrice J₀).toReal (win bg)
        (2 + ceiling bg) (allowanceU bg Mp ch.B) (blockCount A.n)
        (Specification.encode ⟨H,t⟩)) := by
  unfold debitSum
  rw [lintegral_finsetSum _ (fun d _ => ticketB w.toPopulation t d (protect b₀ t r))]
  by_cases s : Fintype.card H.verts ≤ 101 * blockCount A.n
  · have u := table al w.matched w.scale f t s
    rw [← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const] at u
    exact (Finset.sum_le_sum (fun d _ => (whole_invoice w b₀ f (cost d)).1)).trans u
  calc
    _ ≤ ∑ _d : Badge A t, (0:ℝ≥0∞) := Finset.sum_le_sum
      (fun d _ => (whole_invoice w b₀ f (cost d)).2.resolve_left s)
    _ ≤ _ := by simp

omit w b₀ in
theorem p_seedprob_whole (F : NewtonBackground) (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ a : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → A.D.B = F →
       ∀ (X : Sample A.n → Trial A) E C, Venue X E ch Mp C₀ C a →
        ∀ {k : ℕ}, (k:ℝ) ≤ (n:ℝ)^(seedTau bg/2) →
         ∀ M : Menu A bg h₀ k, (∀ H t j d, Whole X ch Mp C₀ C a t d (M H t j)) →
          priorLaw A (E ∩ occurs M X ch Mp) ≤ ENNReal.ofReal (L * (n:ℝ)^(-7*seedTau bg)) := by
  obtain ⟨J,f⟩ := quote F ch Mp C₀ a
  obtain ⟨L,l,h⟩ := Specification.route_sum (scaleRange bg h₀) (price_finite f).1
    (win bg) (2 + ceiling bg) (allowanceU bg Mp ch.B)
    (show 0 < seedTau bg/2 by have := seedTau_pos bg;positivity)
  refine ⟨L,l,?_⟩
  filter_upwards [seedAllow ch a,stamp_budget ch] with n a₁ sb
  intro A hn m X E C w k small M cost
  subst n F
  obtain ⟨σ,b⟩ := w.read
  have p : 0 < (A.n:ℝ) := by linarith only [w.allow.ge]
  rw [inter_comm,← Measure.restrict_apply' w.meas]
  refine (markov w b sb M).trans (le_trans ?_ (sum_coeff l p small))
  refine Finset.sum_le_sum fun j _ => ?_
  apply h A.n (blockCount A.n) (Nat.cast_pos.mp p) (one_le_blockCount w.allow.ge)
  rintro ⟨H,t⟩
  exact whole_cost w b a₁ f (cost H t j)

end
end NewtonI.Seed

