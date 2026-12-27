import CoulombR3.Section3.NearDualRare
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.NearAngle
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o v y : V} {ν : V → Measure RoughPin}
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

variable (cl : r.Clocks B U bM) (fk : K ≠ ⊤)
    (seq : ∀ᶠ n : ℕ in atTop, Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)

variable {e f : LocalEdge P} {F₁ : PulseProfile P e.left e.right}
  {h : Mount a} {Y : Full n} {l' : ℕ} {s' t' Q D₂ : ℝ}

def either (X Y : Mark) : Mark := fun hn hc => X hn hc ∨ Y hn hc

lemma rare_or {X Y : Mark} (a : Stop.Rare r B A D₀ Z M₀ X)
    (b : Stop.Rare r B A D₀ Z M₀ Y) :
    Stop.Rare r B A D₀ Z M₀ (either X Y) :=
  rare_split a b (Eventually.of_forall fun _ {_} {_} {_} _ v => v)

lemma single (p : 1 ≤ (n:ℝ)) (i : name e ∈ Y.edgeSet)
    (lo : (n:ℝ)^mu₀ ≤ Section3.weight B A e)
    (h : ¬Two Y (Section3.total B A (labels hn hc)) ((n:ℝ)^mu₁)) : Only B A hn hc Y e := by
  refine ⟨i,lo,?_⟩
  intro j m ne
  exact le_of_not_gt fun l => h ⟨j,m,name e,i,ne,l.le,
    ((Real.rpow_le_rpow_of_exponent_le p scales_lt.le).trans lo).trans_eq (name_cost B A hn hc e).symm⟩

def near (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A b₀ η : ℝ) (k i j : ℕ) : Mark :=
  fun {_} {P} hn hc => ∃ I Y S, Occurrence r B A b₀ η (r.lo i j) (r.hi i j) k hn hc I Y S ∧
    (¬ Unmarked r hn hc Y ∨ ∃ e : LocalEdge P, Raised B U A Y e)

include num run pr occ in
lemma separate (h : ¬ Unmarked r hn hc D₁ ∨ ∃ e : LocalEdge P, Raised B U A D₁ e)
    (hi : Height r B U A mu₁ n) :
    large r B A b₀ η k i j hn hc ∨
    twins r B A b₀ η k hn hc ∨ surge r B A b₀ η k hn hc := by
  have pn := run.ready.setup.prices.one
  by_cases no : Unmarked r hn hc D₁
  · by_cases two : Two D₁ (Section3.total B A (labels hn hc)) ((n:ℝ)^mu₁)
    · exact .inl ⟨_,_,_,occ,no,.inr two⟩
    obtain ⟨e,x⟩ := h.resolve_left (not_not.mpr no)
    exact .inr (.inr ⟨_,_,_,e,occ.grown,occ.cy,occ.subset,occ.loss,
      single pn x.1 x.2.1 two,heavy hi pr.pref pn x⟩)
  obtain ⟨e,w⟩ := mark_of no
  by_cases two : Two D₁ (Section3.total B A (labels hn hc)) ((n:ℝ)^mu₁)
  · exact .inr (.inl ⟨_,_,e,occ.grown,w,two,occ.loss⟩)
  obtain ⟨weight,paid⟩ := slow_high num run pr w
  have q := (Real.rpow_le_rpow_of_exponent_le pn (slow_large num).le).trans weight
  exact .inr (.inr ⟨_,_,_,e,occ.grown,occ.cy,occ.subset,occ.loss,
    single pn w.1 q two,paid⟩)

include num ix et pb cl fk seq in
theorem proposition_3_23_nearanglecycle :
    Stop.Rare r B A D₀ Z M₀ (near r B U A b₀ η k i j) := by
  obtain ⟨_,run⟩ := seq.exists
  have m := proposition_3_19_twolarge (M₀:=M₀) num ix et pb cl fk seq
  refine rare_split m (rare_or (twins_rare num fk seq) (surge_rare num pb cl fk seq)) ?_
  filter_upwards [seq,height r B U run.panel.pos mu₁_pos] with n run h P hn hc pr hit
  obtain ⟨I,D,S,o,u⟩ := hit
  exact separate num o run pr u h

end
end CoulombR3.Section3.NearAngle
