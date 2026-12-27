-- Adapted from CoulombR3/Section3/RetainSlice.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.RetainOff
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
open CoulombR3.Section3.TwoChords (many_marks separate)
variable {B : Coarse.Kit} [NewtonI.Spread.Short B] {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open CoulombR3.Section3.TwoChords.CoreGraph FirstEquality
open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)
open SimpleGraph.Walk Reduction.Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E H F : Finset (Sym2 V)}
    {p : G.Walk x y} {q : G.Walk y x} {c : G.Walk x x} {n k : ℕ}
    {τ : Sym2 V → ℝ} {d a b : ℝ}

variable {M : Model V} {L₁ : Scene B V} {l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G} {R : ℝ}
    {P : V → PhasePoint} {Y : V → ℝ → PhasePoint} {J : Set ℝ}
    {Ω : Type} [MeasurableSpace Ω] {α β : ℝ≥0∞}
namespace Model

variable {R₁ : ℝ} {h : CoulombR3.Section3.Lag.Circuit V} {P₀ : l.rim → PhasePoint}
    {H₀ : l.rim → ℝ}

def band (M : Model V) (B : Coarse.Kit) (L : RoughSpatialField)
    (l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G) (R d : ℝ) (P : V → PhasePoint) (τ : Sym2 V → ℝ) :=
  M.lap B L l R d (CoulombR3.Section3.Spread.skim l.rim P) (τ ∘ l.label) * M.exterior B L l P τ

def bandMajor (M : Model V) (data : RoughFieldData B.Tbar B.T)
    (l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G) (R d : ℝ) (P : V → PhasePoint) :=
  M.lapMass B data.field l R d (CoulombR3.Section3.Spread.skim l.rim P) *
    M.cost (allFree data V) (outside G l.rimᶜ) l.rimᶜ P

lemma band_m (M : Model V) (B : Coarse.Kit) (L : RoughSpatialField)
    (l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G) (R d : ℝ) (P : V → PhasePoint) :
    Measurable (M.band B L l R d P) := by
  have t : Measurable (fun τ : Sym2 V → ℝ => τ ∘ l.label) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  exact (((M.lap_m ..).of_uncurry_left (x:=CoulombR3.Section3.Spread.skim l.rim P)).comp t).mul (M.exterior_m ..)

lemma bandMajor_m (M : Model V) (data : RoughFieldData B.Tbar B.T)
    (l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G) (R d : ℝ) : Measurable (M.bandMajor data l R d) :=
  ((M.lapMass_m ..).comp (CoulombR3.Section3.Spread.skim_m _)).mul (M.cost_m ..)

lemma time_slice (M : Model V) (data : RoughFieldData B.Tbar B.T)
    (l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G) (R d : ℝ) (P : V → PhasePoint) :
    timeMass G.edgeFinset (M.band B data.field l R d P) ≤ M.bandMajor data l R d P := by
  have s : ∀ i, l.label i ∉ (outside G l.rimᶜ).edgeFinset :=
    fun i => (Finset.mem_sdiff.mp (show l.label i ∈ G.edgeFinset \
      (outside G l.rimᶜ).edgeFinset by rw [off_eq l]; exact l.in_arcs i)).2
  apply separate (f:=M.lap B data.field l R d (CoulombR3.Section3.Spread.skim l.rim P))
    (g:=M.exterior B data.field l P) l.label_inj (edge_split l) s
    (M.lap_m ..).of_uncurry_left (M.exterior_m ..)
  intro τ
  exact le_of_eq (M.unstamped B _ _ (lines_m B data.field P) τ)

lemma ready.off (r : M.ready (allFree data V) G Finset.univ) (S : Finset V) :
    M.ready (allFree data V) (outside G S) S :=
  ⟨fun _ _ => rfl,
    fun i _ u v a c => r.2.1 i (Finset.mem_univ i) u v a.1 c.1,
    fun h i j a => r.2.2 h i j a.1⟩

lemma phase_slice (g : Twice G) (r : M.ready (allFree data V) G Finset.univ)
    (l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G) (R d : ℝ) :
    ∫⁻ P, M.bandMajor data l R d P ≤
      cycleIntegral B data.field l.circ M.C R d (M.p ∘ l.label) (M.q ∘ l.label) *
        (2 * M.bill B ^ l.rimᶜ.card * M.fee) := by
  have e : Finset.univ = Finset.univ.image (fun i : l.rim => i.val) ∪ l.rimᶜ := by
    ext i
    simp
  change (∫⁻ P, M.bandMajor data l R d P ∂Measure.pi (fun _ : V => volume)) ≤ _
  rw [←lap_integral,lintegral_eq_lmarginal_univ 0]
  exact separate (f:=M.lapMass B data.field l R d) (g:=M.cost (allFree data V)
    (outside G l.rimᶜ) l.rimᶜ) Subtype.val_injective e (by simp)
    (M.lapMass_m ..) (M.cost_m ..) (rank_one (off_ring g l.cycle l.clean) (r.off _)) _

end Model

end
end NewtonI.TwoChords
