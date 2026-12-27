import NewtonI.Seed.Source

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


/-- A local price may read a true, anchored edge of the inner graph. -/
def DirectPrice (X : Sample A.n → Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ C a : ℝ)
    (t : Pass bg h₀ H) (d : Badge A t) (r : Bid A t.q) :=
  ∃ (tm : Timer t) (D : Set (Ed t.q)) (L : Inside t → ℝ≥0∞),
    (∀ j ∈ D, j.val ∈ t.J.edgeSet) ∧
    (∀ v, anchorsFit t.turn D v (layout tm v)) ∧ Measurable L ∧
    (∀ P z, X P.P.x = P → Picture P ch Mp C₀ C a t d r tm z D →
      r.value (P.P.x,observedTimes z.1) ≤ L (focus t.J z)) ∧
    ∀ Q v, Window Q ch Mp t d v → Stop.Usable Q ch C₀ C →
      PriceReady Q ch Mp C₀ (decode t) t.q.order.moves t.q D (tagsFor t D) a →
      localCost Q ch a t L D ≤ power A.n (target t)

def Budgeted (X : Sample A.n → Trial A) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (C₀ C a : ℝ) (t : Pass bg h₀ H) (d : Badge A t) (r : Bid A t.q) :=
  Sourced X ch Mp C₀ C a t d r ∨ DirectPrice X ch Mp C₀ C a t d r

variable (w : Venue X E ch Mp C₀ C a) (b₀ : Stop.Known X (qChoice bg err h₀) σ)
include w b₀

lemma direct_invoice (f : Quote A.D.B ch Mp C₀ a J₀) (cost : Budgeted X ch Mp C₀ C a t d r) :
    spend X E ch Mp t d (protect b₀ t r) ≤ debit A ch Mp C₀ a t (marginal ch Mp J₀ t) ∧
    (Fintype.card H.verts ≤ 101*blockCount A.n ∨ spend X E ch Mp t d (protect b₀ t r) ≤ 0) := by
  rcases cost with h|⟨tm,D,L,locality,fit,m,bd,k⟩
  · exact source_invoice w b₀ f h
  have guard : ∀ y v, y ∈ E → (y,v) ∈ (protect b₀ t r).gate → Guard (X y) t :=
    fun _ _ _ h => h.1
  rcases picture_at w.toPopulation D fit w.cal guard (F:=clip t L) (m.min measurable_const)
      (fun P z eq p => min_le_min (bd P z eq ⟨p.guard,p.us,p.reg,p.gate.2,p.seen,p.fan⟩) le_rfl)
    with h|⟨Q,v,Z,h,z,p,mz,j,l⟩
  · exact ⟨h.trans bot_le,.inr h⟩
  have u : Model ch Mp C₀ C a t d (protect b₀ t r) tm Q Z D :=
    ⟨w.cal,w.matched,w.stage,p,mz,fun _ e => (j _ e).imp fun _ a => a.2,locality,v,h⟩
  exact ⟨l.trans (debit_mono t (u.both f m (k Q v h z p))),.inl u.size⟩

lemma direct_markov (M : Menu A bg h₀ k) {U : Set (Sample A.n)}
    (pay : ∀ y ∈ E, y ∈ U → 1 ≤ total b₀ E ch Mp M y) :
    (priorLaw A).restrict E U ≤
      ∑ j, ∑ s, ∫⁻ y, line b₀ E ch Mp M y j s ∂priorLaw A := by
  have b (j : Fin k) (s : RoutesOf bg h₀ A.n) :
      Measurable fun y => line b₀ E ch Mp M y j s := sumB w b₀ _ _
  have u (j : Fin k) : Measurable (fun y => ∑ s, line b₀ E ch Mp M y j s) :=
    Finset.measurable_sum _ (fun s _ => b j s)
  have m : Measurable (total b₀ E ch Mp M) := Finset.measurable_sum _ (fun i _ => u i)
  refine (measure_mono_ae ?_).trans
    ((meas_ge_le_lintegral_div m.aemeasurable one_ne_zero ENNReal.one_ne_top).trans ?_)
  · filter_upwards [ae_restrict_mem w.meas] with y hy
    exact pay y hy
  rw [div_one]
  refine (setLIntegral_le_lintegral E _).trans ?_
  unfold total
  rw [lintegral_finsetSum _ (fun i _ => u i)]
  exact Finset.sum_le_sum fun i _ => (lintegral_finsetSum _ (fun s _ => b i s)).le

lemma direct_cost (al : SeedAllow ch a A.n) (f : Quote A.D.B ch Mp C₀ a J₀)
    (cost : ∀ d, Budgeted X ch Mp C₀ C a t d r) :
    (∫⁻ y, debitSum b₀ E ch Mp t r y ∂priorLaw A) ≤
      ENNReal.ofReal (Specification.entryFee (basePrice J₀).toReal (win bg)
        (2 + ceiling bg) (allowanceU bg Mp ch.B) (blockCount A.n)
        (Specification.encode ⟨H,t⟩)) := by
  unfold debitSum
  rw [lintegral_finsetSum _ (fun d _ => ticketB w.toPopulation t d (protect b₀ t r))]
  by_cases s : Fintype.card H.verts ≤ 101 * blockCount A.n
  · have u := table al w.matched w.scale f t s
    rw [← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const] at u
    exact (Finset.sum_le_sum (fun d _ => (direct_invoice w b₀ f (cost d)).1)).trans u
  calc
    _ ≤ ∑ _d : Badge A t, (0:ℝ≥0∞) := Finset.sum_le_sum
      (fun d _ => (direct_invoice w b₀ f (cost d)).2.resolve_left s)
    _ ≤ _ := by simp

omit w b₀ in
theorem p_seedprob_direct (F : NewtonBackground) (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ a : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → A.D.B = F →
       ∀ (X : Sample A.n → Trial A) E C, Venue X E ch Mp C₀ C a →
        ∀ {k : ℕ}, (k:ℝ) ≤ (n:ℝ)^(seedTau bg/2) →
         ∀ M : Menu A bg h₀ k, (∀ H t j d, Budgeted X ch Mp C₀ C a t d (M H t j)) →
          ∀ U : Set (Sample A.n),
          (∀ {σ : Arc.Parameters} (b : Stop.Known X (qChoice bg err h₀) σ), StampBudget ch A.n →
             ∀ y ∈ E, y ∈ U → 1 ≤ total b E ch Mp M y) →
          priorLaw A (E ∩ U) ≤ ENNReal.ofReal (L * (n:ℝ)^(-7*seedTau bg)) := by
  obtain ⟨J,f⟩ := quote F ch Mp C₀ a
  obtain ⟨L,l,h⟩ := Specification.route_sum (scaleRange bg h₀) (price_finite f).1
    (win bg) (2 + ceiling bg) (allowanceU bg Mp ch.B)
    (show 0 < seedTau bg/2 by have := seedTau_pos bg;positivity)
  refine ⟨L,l,?_⟩
  filter_upwards [seedAllow ch a,stamp_budget ch] with n a₁ sb
  intro A hn m X E C w k small M cost U pay
  subst n F
  obtain ⟨σ,b⟩ := w.read
  have p : 0 < (A.n:ℝ) := by linarith only [w.allow.ge]
  rw [inter_comm,← Measure.restrict_apply' w.meas]
  refine (direct_markov w b M (pay b sb)).trans (le_trans ?_ (sum_coeff l p small))
  refine Finset.sum_le_sum fun j _ => ?_
  apply h A.n (blockCount A.n) (Nat.cast_pos.mp p) (one_le_blockCount w.allow.ge)
  rintro ⟨H,t⟩
  exact direct_cost w b a₁ f (cost H t j)

end
end NewtonI.Seed




