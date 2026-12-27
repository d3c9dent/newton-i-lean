import NewtonI.Seed.Cost
import NewtonI.Seed.Visible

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

variable (w : Venue X E ch Mp C₀ C a) (b₀ : Stop.Known X (qChoice bg err h₀) σ)
include w b₀

lemma invoice (f : Quote A.D.B ch Mp C₀ a J₀) (cost : PricedOn X ch Mp C₀ C a t d r) :
    spend X E ch Mp t d (protect b₀ t r) ≤ debit A ch Mp C₀ a t (marginal ch Mp J₀ t) ∧
    (Fintype.card H.verts ≤ 101*blockCount A.n ∨ spend X E ch Mp t d (protect b₀ t r) ≤ 0) := by
  obtain ⟨tm,L,m,bd,k⟩ := cost
  have guard : ∀ y v, y ∈ E → (y,v) ∈ (protect b₀ t r).gate → Guard (X y) t :=
    fun _ _ _ h => h.1
  rcases picture w.toPopulation w.cal guard (F:=clip t L) (m.min measurable_const)
      (major_clip b₀ bd) with h|⟨Q,v,Z,h,z,p,mz,j,l⟩
  · exact ⟨h.trans bot_le,.inr h⟩
  have u : Model ch Mp C₀ C a t d (protect b₀ t r) tm Q Z :=
    ⟨w.cal,w.matched,w.stage,p,mz,fun _ e => (j _ e).imp fun _ a => a.2,fun _ h => False.elim h,v,h⟩
  obtain ⟨S,ms,sub,eq⟩ := u.visible L
  rw [eq] at l
  refine ⟨l.trans (debit_mono t (u.both f (m.indicator ms) (k _ _ h z p S ms ?_))),.inl u.size⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := sub hy
  obtain ⟨P,e,i⟩ := j x hx
  exact ⟨P,x,e,⟨i.guard,i.us,i.reg,i.gate.2,i.seen,i.fan⟩,rfl⟩

def debitSum (E : Set (Sample A.n)) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (t : Pass bg h₀ H) (r : Bid A t.q) (y : Sample A.n) :=
  ∑ d : Badge A t, ticket X E ch Mp t d (protect b₀ t r) y

lemma sumB (t : Pass bg h₀ H) (r : Bid A t.q) :
    Measurable (debitSum b₀ E ch Mp t r) :=
  Finset.measurable_sum _ fun d _ => ticketB w.toPopulation t d (protect b₀ t r)

lemma valid_cost (al : SeedAllow ch a A.n) (f : Quote A.D.B ch Mp C₀ a J₀)
    (cost : ∀ d, PricedOn X ch Mp C₀ C a t d r) :
    (∫⁻ y, debitSum b₀ E ch Mp t r y ∂priorLaw A) ≤
      ENNReal.ofReal (Specification.entryFee (basePrice J₀).toReal (win bg)
        (2 + ceiling bg) (allowanceU bg Mp ch.B) (blockCount A.n)
        (Specification.encode ⟨H,t⟩)) := by
  unfold debitSum
  rw [lintegral_finsetSum _ (fun d _ => ticketB w.toPopulation t d (protect b₀ t r))]
  by_cases s : Fintype.card H.verts ≤ 101 * blockCount A.n
  · have u := table al w.matched w.scale f t s
    rw [← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const] at u
    exact (Finset.sum_le_sum (fun d _ => (invoice w b₀ f (cost d)).1)).trans u
  calc
    _ ≤ ∑ _d : Badge A t, (0:ℝ≥0∞) := Finset.sum_le_sum
      (fun d _ => (invoice w b₀ f (cost d)).2.resolve_left s)
    _ ≤ _ := by simp

end
end NewtonI.Seed



