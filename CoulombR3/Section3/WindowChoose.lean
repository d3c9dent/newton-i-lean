import CoulombR3.Section3.WindowBranch
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.WindowTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord NearAngle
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

open PrefixMass
variable {p : LocalTestParams} (tr : Stop.Track B A P) {s₁ s₂ : ℝ}
variable (hit : Hit B U p A s₁ s₂ e F₁) {E₀ : Set ℝ}
variable (duo : Duo r B A b₀ η k hn hc e f I₀ Y)
    (pair : Duo r B A b₀ η k hn hc e f I₀ (a.J.map H.hom))
    (rk : graphNullity (a.J.map H.hom).coe = 0)
    (ii : i ≤ r.g+1)

variable {u₁ u₂ : Core a.q a.J}
    (el : label a.q u₁.val = name e) (fl' : label a.q u₂.val = name f)
    (root : a.ξ.val.val = e.left)
    (tab : Pins.Timetable P B U r.base A d bM)
    {req : Pins.Request n} (legal : a.Legal B U A k b hn hc req)
    (given : name e ∈ req.prescribed)
    (elig : t₀ ∈ a.useTimes B U A d bM Z k b hn hc req)
variable (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (rel : p₁.RelationAt P (project a.q t₀) z₂)
    (level : e.initialScale ≤ Q)

variable (hm : 1 ≤ bM) (bdm : bM*(n:ℝ)^(-3*p.nu+3*p.chi) ≤ band n p)
  (ht : Height r B U A mu₁ n) (est : Tails p U A n)
  (dd : d ≤ p.nu) (eq : r.base.a = p.a)
  (qp : 0 < Q) (qu : Q ≤ 2*e.initialScale)

variable (st : FirstEquality.Stable r B U A n) (sz : Fintype.card a.J.verts ≤ l)

variable (narrow : p.lamStar < mu₁/10^6)
    (double : Two (a.J.map H.hom) (Section3.total B A (labels hn hc)) ((n:ℝ)^mu₁))
    (cheap : Section3.weight B A f < (n:ℝ)^(-alpha0))
    (cut : removed a = some (name f))

variable (qd : (n:ℝ)^(-(1/3:ℝ)) ≤ Q)
    (q₁ : Quick r B A hn hc a f)

variable (cyc : graphNullity (a.J.map H.hom).coe ≠ 0)
    (dark : ¬ Two (a.J.map H.hom) (Section3.total B A (labels hn hc)) ((n:ℝ)^mu₁))
    {w₁ : a.J.verts × a.J.verts} (miss : loose a w₁)

variable (weakBridge : Ring a.J (name f) → (n:ℝ)^(-alpha0) ≤ Section3.weight B A f)
    (att : h.Attached e)

variable (u : Only B A hn hc (a.J.map H.hom) e)
  (g : Grown r B A b₀ η k (labels hn hc) I₀ (a.J.map H.hom))
  (bm : 0 ≤ bM) (fund : Frame.Funds r B U bM l n)
  (tg : Pivot.Tight B data.field n) (source : Pivot.Contact r B A n)
  (paid : Pivot.Rates B (Frame.reach B r U) (spacing U bM) (Mount.width r B U) n)
  (m : Modest r B U bM A θ l n)

variable (pp : prepaid A n ≤ power n θ)

variable (log₁ : logOK r.p A n)

variable (fq : quickFactor r B U A l n ≤ power n θ)

variable (room : 100*θ ≤ p.nu) (low : treeFactor r B U A l n ≤ power n θ)

variable (ls : VelocityTest.limit r k η ≤ l)

def atRoot (H : Full n) : Mode H → Option (Fin n)
  | .plain => none
  | .specified _ ξ _ => some ξ.val.val

include num tr log₁ in
lemma choose_cut (J : H.coe.Subgraph) (ξ : J.verts) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) (fp : (n:ℝ)^(-(6/5):ℝ) ≤ Section3.weight B A f) :
    ∃ (flag : Fin 3) (cut : Option (Sym2 J.verts)), Allowed r B A hn hc cut ∧
      ∀ a : Route r H, a.mode = .specified J ξ cut →
      (flag = 0 ∧ graphNullity (a.J.map H.hom).coe = 0) ∨
      (flag = 1 ∧ Quick r B A hn hc a f) ∨
      (flag = 2 ∧ graphNullity (a.J.map H.hom).coe ≠ 0 ∧
        ¬ Two (a.J.map H.hom) (Section3.total B A (labels hn hc)) ((n:ℝ)^mu₁) ∧
        (Ring a.J (name f) → (n:ℝ)^(-alpha0) ≤ Section3.weight B A f)) := by
  by_cases zero : graphNullity (J.map H.hom).coe = 0
  · refine ⟨0,none,fun _ h => by contradiction,fun a v => .inl ⟨rfl,?_⟩⟩
    rw [(Mode.specified.inj v).1];exact zero
  by_cases two : Two (J.map H.hom) (Section3.total B A (labels hn hc)) ((n:ℝ)^mu₁)
  · refine ⟨1,none,fun _ h => by contradiction,fun a v => .inr (.inl ⟨rfl,.inr ?_⟩)⟩
    rw [(Mode.specified.inj v).1];exact two
  by_cases t : Ring J (name f) ∧ Section3.weight B A f < (n:ℝ)^(-alpha0)
  · obtain ⟨c,w,u⟩ := decide_cut num tr t.2 log₁ fp t.1 hn hc
    refine ⟨1,c,w,fun a v => .inr (.inl ⟨rfl,.inl ⟨t.2,?_⟩⟩)⟩
    exact (congrArg (Spread.marked H) v).trans u
  refine ⟨2,none,fun _ h => by contradiction,fun a v => .inr (.inr ⟨rfl,?_⟩)⟩
  rw [(Mode.specified.inj v).1]
  exact ⟨zero,two,fun m => le_of_not_gt (fun u => t ⟨m,u⟩)⟩

def row (em : name e ∈ H.edgeSet) (fm : name f ∈ H.edgeSet)
    (i : Bin n) (flag : Fin 3) : RowKey H :=
  ((⟨e.left,H.edge_vert (show H.Adj _ _ from em)⟩,
    ⟨e.right,H.edge_vert (show H.Adj _ _ from em).symm⟩),
   (⟨f.left,H.edge_vert (show H.Adj _ _ from fm)⟩,
    ⟨f.right,H.edge_vert (show H.Adj _ _ from fm).symm⟩),i,flag)

def entry (em : name e ∈ H.edgeSet) (fm : name f ∈ H.edgeSet)
    (i : Bin n) (flag : Fin 3) : Fin (rowCount H) :=
  (Fintype.equivFin _) (row em fm i flag)

lemma next_row (em : name e ∈ H.edgeSet) (fm : name f ∈ H.edgeSet)
    (i : Bin n) (flag : Fin 3) (ok₁ : f ∈ usable B A e) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :
    assignRow B A e hn hc H (entry em fm i flag) = some ⟨f,ok₁⟩ := by
  simp [assignRow,entry,row,labels_inverse,ok₁]

lemma get_row (em : name e ∈ H.edgeSet) (fm : name f ∈ H.edgeSet)
    (i : Bin n) (flag : Fin 3) :
    book r B U bM L p A θ l n ⟨⟨H,a⟩,entry em fm i flag⟩ =
      VelocityTest.safe (response a B U bM L p A (2*bin n i) l e f flag) B U A θ := by
  simp only [book,entry,Equiv.symm_apply_apply];rfl

end
end CoulombR3.Section3.WindowTest
