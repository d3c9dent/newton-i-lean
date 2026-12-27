import CoulombR3.Section3.SpreadPrice
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {D₁ : Full n} {j₁ : ℕ}

variable (num : Numbers r θ η) (ix : Indices r b₀ θ k i j) (et : 0 < η)
    (occ : Occurrence r B A b₀ η (r.lo i j) (r.hi i j) k hn hc I₀ D₁ S₀)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pb : lim r.g k η ≤ b) (pr : FirstEquality.Prepared r B A D₀ Z M₀ hn hc)
    (pres : Pressure U P B A) (lic : Licensed r U P B A)
    (sample : Sample n (minR r B) (sizeR r B) B.T B.Tbar A)
    (bd : TreeVolume.Bounded r B A n) (ok : Scale r B A P)
    (fl : trials r ≤ (n:ℝ)^θ)
    (en : allFees r B data.field A (trials r) (VelocityTest.limit r k η) n ≤ power n θ)

def large (r : Coordinates.Range) (B : ExtendedBackground) (A b₀ η : ℝ) (k i j : ℕ) : Mark :=
  fun hn hc => ∃ I D S, Occurrence r B A b₀ η (r.lo i j) (r.hi i j) k hn hc I D S ∧
    Unmarked r hn hc D ∧ Case B A hn hc D

def request (r : Coordinates.Range) (B : ExtendedBackground) (L : RoughSpatialField)
    (A η θ : ℝ) (k i j n : ℕ) : VelocityTest.Plan r n (countM θ) :=
  fun {H} a s => order a B L A θ (trials r) (r.lo i j) (rate r (r.hi i j) (a.J.map H.hom))
    (level s) (VelocityTest.limit r k η)

include num ix et run pb pr pres lic sample bd ok fl en in
lemma admit (v : large r B A b₀ η k i j hn hc) :
    (file (request r B data.field A η θ k i j n) B U A θ).Admits
      B U bM d ε D₀ Z A b₀ η k b hn hc := by
  obtain ⟨I,Y,S,hit,no,u⟩ := v
  have tab := run.ready.tables.tab P pr.pref
  obtain ⟨win⟩ := windows tab hn hc hit.cy
  obtain ⟨s,p,me,low,up,e,m,hi⟩ := obtain_level num ix hit u
  refine enroll_cut hit.cy hit.subset win.left lic hit.grown s ?_
  intro H a h sel vc
  subst Y
  have size : Fintype.card a.J.verts ≤ VelocityTest.limit r k η :=
    Route.inside_size hit.grown.done.2.2.2.2.1
  have c := unmarked_clear vc no
  have fp : 1 ≤ trials r := by
    have g : 1 ≤ r.g := Nat.succ_le_iff.mpr (Nat.zero_lt_of_lt hit.grown.small)
    unfold trials; linarith [show 1 ≤ (r.g:ℝ) by exact_mod_cast g]
  obtain ⟨branch,saving,cap⟩ := price num ix et vc hit run.panel.pos pres lic win.left sel u low m hi
  have legal := win.legal tab vc hit.grown pb (exempt vc sel)
  exact ⟨order_cost num p ix.al.le ix.ap.le run sample size c fp fl en saving,
    order_capture num p branch ix.al.le ix.ap.le vc run sample bd hit.grown ok me up size c fp fl cap
      legal (fun _ v => win.finds legal hit.cy hit.subset hit.positive (hit.test _) v)⟩

end
end CoulombR3.Section3.Spread
