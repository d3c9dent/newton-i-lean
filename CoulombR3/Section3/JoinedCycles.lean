import CoulombR3.Section3.JoinedHighRare
import CoulombR3.Section3.WindowTheorem
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment
open Spread VelocityTest Anchor Reduction Coordinates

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

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (s₀ : Sample n (minR r B) (sizeR r B) B.T B.Tbar A) (bd : TreeVolume.Bounded r B A n)
    {τ u₁ J₂ F Y₁ : ℝ}


open Residence
namespace Paper

variable {α β γ : ℝ≥0∞} {μ Q : ℝ} {e : LocalEdge P}
  {T : Set (Pins.Times n)} {ρ : I → RoughPin → ℝ≥0∞}
  {w₂ : Fin 2 → a.J.verts × a.J.verts} {Z₀ : a.J.verts → PhasePoint}

open CoreGraph
variable {f : Fin 2 → V × V} {i₀ : Fin 2} {g : Frame D I}
    {Y₀ : V → ℝ → PhasePoint} {x₀ y₀ : V} {S : Finset V}
    {h₂ : Slots G (I ⊕ Fin 2)}


variable (rk : 2 ≤ graphNullity (a.J.map H.hom).coe)

variable {I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {a₁ b₁ : ℝ}
    {apex : Option (LocalEdge P)} {M₁ : ℝ}
    {L₁ : Level n (Paper.limit r B) μ C}
    {Y₂ : a.J.verts → ℝ → PhasePoint} {G₁ : SimpleGraph a.J.verts}
    {S₁ : Finset a.J.verts} {h : Mount a}
    {j₁ : Core a.q a.J}
    (occ : Occurrence r B A b₀ η a₁ b₁ k hn hc I₀ (a.J.map H.hom) S₀)
    (l₀ : (Seat.zero a).Lives B U bM d Z A k b hn hc t₀)
    (rel : (Seat.zero a).RelationAt P (project a.q t₀) z₂)

variable (env : Setting a B U A ε D₀ Z b₀ μ C k hn hc apex)
    (ch : Channels a w₂)
    {s₂ : Slots G₁ (I ⊕ Fin 2)}
    {p₂ : I → RoughPin}
    {Y₃ : a.J.verts → ℝ → PhasePoint}

variable {y₁ : Input h.slot} {mode : Bool} {Q₀ : ℝ}
    (wt : h.Witness B U L bM l P mode (record a (project a.q t₀) z₂).1 y₁)
    (att : h.Attached e)
    (only : Only B A hn hc (a.J.map H.hom) e)
    (num : Numbers r θ η)
    (panel : Panel r B U bM ε d Z D₀ A M₁ k b n data)

attribute [local instance high] leftType

variable (cell : Margin r B U bM θ l n)
    (ok : VelocityTest.Scale r B A P) (card : Fintype.card a.J.verts ≤ l)
    (cl : clear a) (small : SmallEdges B A mu₀ hn hc (a.J.map H.hom))
    (base₀ : Setting a B U A ε D₀ Z b₀ mu₀ C k hn hc none)
    (base₁ : Setting a B U A ε D₀ Z b₀ mu₁ C k hn hc (some e))
    {low : Level n (Paper.limit r B) mu₀ C}
    {high : Level n (Paper.limit r B) mu₁ C}

variable (lf : C*(n:ℝ)^(1/3:ℝ) ≤ low.fixed)
  (hf : C/Q ≤ high.fixed) (qp : 0 < Q) (up : e.initialScale ≤ Q) (dw : Q ≤ 2*e.initialScale)
  (rule : high.direct = true → FirstRange B A e)
  {gap : ℝ}

variable (wit : h.Witness B U data.field bM l P mode (record a (project a.q t₀) z₂).1 y₁)

variable {req : Pins.Request n} {price : ℝ≥0∞}
    (cap : ENNReal.ofReal (inverseTree a.q a.J (Section3.total B A (labels hn hc))) ≤ price)
    (run₁ : Equipped r B U bM ε d Z D₀ A b₀ η θ M₁ k b n K data)
    (legal : a.Legal B U A k b hn hc req)
    (given : name e ∈ req.prescribed) (li : Licensed r U P B A)
    (fund : Frame.Funds r B U bM l n) (bm : 0 ≤ bM)

variable (pd : 0 < gap) (law : UniformFees r B U A n)
    (sq : (n:ℝ)^(-(1/3:ℝ)) ≤ Q)

variable (pn : 1 ≤ (n:ℝ)) (ap : 0 < A) (cp : 0 ≤ C)
    (ul : a₁ ≤ r.α)
    (fl : low.fixed = C*(n:ℝ)^(1/3:ℝ)) (fh : high.fixed = C/Q)

variable (toll₀ : smallLow r B data.field A C l n ≤ power n θ)
    (toll₁ : smallHigh r B U bM A C l n ≤ power n θ)
    (et : 0 < η)
    (pb : lim r.g k η ≤ b)

variable (r₀ : Residence.Control r B U A (Paper.limit r B) mu₀ C n)
    (r₁ : Residence.Control r B U A (Paper.limit r B) mu₁ C n)
    (na : ¬ NearAngle.Raised B U A (a.J.map H.hom) e)

variable (ix : Indices r b₀ θ k i j)
    (pr : FirstEquality.Prepared r B A D₀ Z M₀ hn hc)
    (clock : r.Clocks B U bM) (fk : K ≠ ⊤)
    (seq : ∀ᶠ n : ℕ in atTop, Equipped r B U bM ε d Z D₀ A b₀ η θ M₁ k b n K data)

variable (indices : ∀ i ≤ r.g, ∀ j < r.J, Indices r b₀ θ k i j)
    (slim : r.p.lamStar < mu₁/10^6) (tiny : 100*θ ≤ r.base.nu) (step₀ : d ≤ r.base.nu)

def cycleAt (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (i j : ℕ) : Mark :=
  fun {_} {_} hn hc => Stop.cycleEnd r B A (labels hn hc) i j

def cycles (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) : Mark :=
  fun {_} {_} hn hc => ∃ i ≤ r.g, ∃ j < r.J, Stop.cycleEnd r B A (labels hn hc) i j

include run₁ pr ix in
lemma partition (x : cycleAt r B A i j hn hc) :
    (Spread.large r B A b₀ η k i j hn hc ∨ NearAngle.near r B U A b₀ η k i j hn hc) ∨
    lowEvent r B A b₀ η k i j hn hc ∨
    highEvent r B U A b₀ η k i j true hn hc ∨ highEvent r B U A b₀ η k i j false hn hc := by
  obtain ⟨I,Y,S,h⟩ := trigger pr run₁.panel.pos run₁.ready.grow ix x
  by_cases no : Unmarked r hn hc Y
  · by_cases paid : Spread.Case B A hn hc Y
    · exact .inl (.inl ⟨_,_,_,h,no,paid⟩)
    have rk : 2 ≤ graphNullity Y.coe :=
      Nat.le_of_not_gt fun t => paid (.inl (Nat.le_of_lt_succ t))
    by_cases small : SmallEdges B A mu₀ hn hc Y
    · exact .inr (.inl ⟨_,_,_,h,rk,no,small⟩)
    unfold SmallEdges at small
    push Not at small
    obtain ⟨j₀,m,t⟩ := small
    let e := labels hn hc j₀
    have eq : name e = j₀ := labels_spec hn hc j₀ (SimpleGraph.not_isDiag_of_mem_edgeSet ⊤ (Y.edgeSet_subset m))
    have u : Only B A hn hc Y e := NearAngle.single run₁.ready.setup.prices.one
      (eq.symm ▸ m) t.le (fun p => paid (.inr p))
    by_cases bad : NearAngle.Raised B U A Y e
    · exact .inl (.inr ⟨_,_,_,h,.inr ⟨_,bad⟩⟩)
    by_cases range : FirstRange B A e
    · exact .inr (.inr (.inl ⟨_,_,_,_,h,rk,u,bad,iff_of_true rfl range⟩))
    exact .inr (.inr (.inr ⟨_,_,_,_,h,rk,u,bad,iff_of_false Bool.false_ne_true range⟩))
  exact .inl (.inr ⟨_,_,_,h,.inl no⟩)

include num et pb clock fk seq ix in
lemma cycle_rare : Stop.Rare r B A D₀ Z M₀ (cycleAt r B A i j) := by
  refine rare_split (NearAngle.rare_or (proposition_3_19_twolarge num ix et pb clock fk seq)
      (NearAngle.proposition_3_23_nearanglecycle num ix et pb clock fk seq))
    (NearAngle.rare_or (low_rare num et pb ix clock fk seq)
      (NearAngle.rare_or (high_rare num et pb clock fk seq i j true)
        (high_rare num et pb clock fk seq i j false))) ?_
  filter_upwards [seq] with n run P hn hc pr x
  exact partition run ix pr x

include num et pb clock fk seq indices in
/-- §3.22, p:cycles. This is the actual stopping test with the finite union
over both coordinate lists. No choice of a chord, a shell or a core is assumed. -/
theorem proposition_3_31_cycles :
    Stop.Rare r B A D₀ Z M₀ (cycles r B A) := by
  let rows := Finset.range (r.g+1)
  let columns := Finset.range r.J
  let X (i : ℕ) : Mark := WindowTest.family (cycleAt r B A i) columns
  have paid : Stop.Rare r B A D₀ Z M₀ (WindowTest.family X rows) := by
    refine WindowTest.rare_family (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) ?_
    intro i hi
    refine WindowTest.rare_family (Finset.nonempty_range_iff.mpr r.active.ne') ?_
    intro j hj
    exact cycle_rare num et pb (indices _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ (Finset.mem_range.mp hj)) clock fk seq
  refine rare_mono paid ?_
  filter_upwards with n P hn hc _ h
  obtain ⟨i,p,j,q,u⟩ := h
  exact ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le p),j,Finset.mem_range.mpr q,u⟩

include num et pb clock fk seq indices slim tiny step₀ in
theorem all_alerts :
    Stop.Rare r B A D₀ Z M₀ (fun hn hc => Stop.alert r B A hn hc) :=
  rare_split (proposition_3_31_cycles num et pb clock fk seq indices)
    (WindowTest.local_tests num et pb clock fk seq slim tiny step₀)
    (Eventually.of_forall fun _ {_} {_} {_} _ x => x)

end Paper

end
end CoulombR3.Section3.TwoChords
