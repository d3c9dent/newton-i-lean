import NewtonI.Speed.Book

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Speed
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
   {t₀ : H.verts → ℝ}
   {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}
open NewtonI.Seed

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

open VelocityTest (keptSet Two upEdge downEdge imageEdge sub_product)
variable {e₀ f : PairId A.n} {M x ζ ρ h : ℝ}
open VelocityTest (code code_mem place)
variable {i₀ i₁ : Fin A.n} {r₀ s W : ℝ}
variable {P₁ : Trial A} {z' : TreeVolume.Config (Ed t.q)}
  {u v y₁ : t.J.verts}
open Specification (twig)
variable {b b' : t.J.verts → RoughPin} {z₀ : PhasePoint}
open Specification (replant_at)
variable {S : Set (Inside t)} {j : Core t.q t.J}
open NewtonI.Tree.PriceData
open VelocityTest (many)
variable {K : ℝ≥0∞}
open Specification (insideCost)
variable {test : Trial A → Prop} {b₀ : Stop.Known X (qChoice bg err h₀) σ}
variable {menu : Menu A bg h₀ k}
variable {f₁ : Edge A.n} {R : ℝ}

def alarmSet (X : Sample A.n → Trial A) (ρ h : ℝ) :=
  {y | ∃ e f, Alarm (X y) ρ h e f}

theorem alarm_bound (F : NewtonBackground) (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ : ℝ)
    (ha : 0 < a) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, A.n = n → A.D.B = F →
       ∀ (X : Sample A.n → Trial A) E C, Venue X E ch Mp C₀ C a →
        ∀ {ρ h}, Row bg ρ h →
          priorLaw A (E ∩ alarmSet X ρ h) ≤ ENNReal.ofReal (L*(n:ℝ)^(-7*seedTau bg)) := by
  obtain ⟨L,l,k⟩ := p_seedprob_on F ch Mp C₀ a
  have cnt : ∀ᶠ n : ℕ in atTop, (amount bg:ℝ) ≤ (n:ℝ)^(seedTau bg/2) :=
    ((tendsto_rpow_atTop (half_pos (seedTau_pos bg))).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  refine ⟨L,l,?_⟩
  filter_upwards [k,cnt,fine ch ha,fixedFee_eventual ch a C₀,(up bg).eventually_ge_atTop (2*bg.M)]
    with n k small f c cap
  intro A hn eq X E C w ρ h row
  subst n
  obtain ⟨σ,b⟩ := w.read
  refine (measure_mono ?_).trans (k rfl eq X E C w small (board b ρ h) ?_)
  · rintro y ⟨hy,e,f,hit⟩
    exact ⟨hy,admission w hy cap row hit b⟩
  intro H t j d
  exact price (b₀:=b) w.cal f c w.matched row t _ _ _ d


end
end NewtonI.Speed
