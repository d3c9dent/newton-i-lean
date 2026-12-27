import CoulombR3.Section3.WindowCycle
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

include hit pair dark in
lemma singleton : Only B A hn hc (a.J.map H.hom) e := by
  have pn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have bp : (n:ℝ)^mu₀ ≤ Section3.weight B A e :=
    (Real.rpow_le_rpow_of_exponent_le pn (by norm_num [mu₀] : mu₀ ≤ 3/10)).trans hit.big
  refine ⟨pair.first,bp,?_⟩
  intro j m ne
  by_contra! bad
  exact dark ⟨j,m,name e,pair.first,ne,bad.le,by rw [name_cost];exact (Real.rpow_le_rpow_of_exponent_le pn scales_lt.le).trans bp⟩

include num et hit pair weakBridge in
lemma seen_on_ring {j : Sym2 (Fin n)} (cy₀ : Ring a.J j) :
    (n:ℝ)^(-alpha0) ≤ Section3.total B A (labels hn hc) j := by
  have pn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  by_cases x : j = name f
  · rw [x,name_cost];exact weakBridge (x ▸ cy₀)
  by_cases v : j = name e
  · rw [v,name_cost]
    exact (Real.rpow_le_rpow_of_exponent_le pn
      (by norm_num [alpha0,beta0,gamma0] : -alpha0 ≤ 3/10)).trans hit.big
  obtain ⟨q,cy,rfl⟩ := cy₀
  have mem : onEdges a.J q ∈ (a.J.map H.hom).edgeSet := by
    rw [onEdges_eq,Subgraph.edgeSet_map]
    refine ⟨_,?_,rfl⟩
    rw [←a.J.image_coe_edgeSet_coe]
    exact ⟨q,(Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp cy).1,rfl⟩
  have s := num.funds.1
  refine (Real.rpow_le_rpow_of_exponent_le pn ?_).trans (fresh_pair et pair _ mem v x).1
  norm_num [mu₁,alpha0,beta0,gamma0] at s ⊢
  linarith

include num et hit pair weakBridge miss in
lemma visible (h : Mount a) : PhysicalPin.Visible h B A P w₁ := by
  have lit {x y : a.J.verts} (adj : a.J.coe.Adj x y) (tri : Pivot.Triangle h.toFrame x y) :
      PhysicalPin.ClearPin a B A P (h.idx x) := by
    have q := seen_on_ring num et hit pair weakBridge (triangle_cycle adj tri)
    rw [label,a.turn.names] at q
    change _ ≤ Section3.weight B A (labels hn hc
      s((a.turn.child (h.idx x).val).val,(a.turn.father (h.idx x).val).val)) at q
    rw [Restoration.price_eq hn hc B A (a.turn.ne _)] at q
    exact q
  refine ⟨?_,lit miss.1,lit miss.1.symm⟩
  have q := seen_on_ring num et hit pair weakBridge (loose_cycle miss)
  rw [Section3.total,Restoration.price_eq hn hc B A miss.ne] at q
  exact q

end
end CoulombR3.Section3.WindowTest
