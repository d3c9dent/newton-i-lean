import CoulombR3.Section3.WindowPaths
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

include rk in
lemma kept_core (m : name e ∈ (a.J.map H.hom).edgeSet) :
    ∃ u : Core a.q a.J, label a.q u.val = name e := by
  have h : name e ∈ keptSet a := by rw [all_kept rk];exact (Set.Finite.mem_toFinset _).mpr m
  obtain ⟨j,q,w⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h).1
  rw [Subgraph.edgeSet_map] at m
  obtain ⟨y,hy,t⟩ := m
  have yj : y = j := embed_inj H (t.trans w.symm)
  exact ⟨⟨⟨_,mem_edgeFinset.mp q⟩,yj ▸ hy⟩,w⟩

include el in
lemma endpoints :
    ((a.turn.child u₁.val).val = e.left ∧ (a.turn.father u₁.val).val = e.right) ∨
    ((a.turn.child u₁.val).val = e.right ∧ (a.turn.father u₁.val).val = e.left) := by
  rw [label,a.turn.names] at el
  exact Sym2.eq_iff.mp el

include el root rk in
lemma father : a.turn.father u₁.val = a.ξ.val := by
  rcases endpoints el with h|h
  · have eq : a.turn.child u₁.val = a.origin := by
      rw [Route.origin,a.fixed ((rank_map _ a.conn).trans rk)]
      exact Subtype.ext (h.1.trans root.symm)
    exact False.elim (a.away.ne _ eq)
  exact Subtype.ext (h.2.trans root.symm)

def chair (a : Route r H) (u : Core a.q a.J) : Seat a where
  u := fun v _ => pin (v u.val)
  use := {u.val}
  meas := by unfold pin; fun_prop
  loc := pin_local _
  onJ := by rintro j (rfl : j = u.val);exact u.2

include rk root el in
lemma fits (v : TreeVolume.Times a.q) : (chair a u₁).Fitting v := by
  intro j mj mark
  have eq : j = u₁.val := mj
  subst j
  let c := scene a.q a.i v ((chair a u₁).u v) a.F a.S
  have bs : Coordinates.Tree.Basis c.L a.q.order.forest a.q.order.R a.q.order.z
      (putTimes a.q v) (setRoot a.q.order.blank a.q.order.R a.q.order.moves (putTimes a.q v)
        ((chair a u₁).u v)) := Coordinates.Tree.basis a.sound.ac a.sound.assign a.sound.sub a.sound.mt _ _
  have rp : c.L.parent a.ξ.val = none :=
    bs.root_iff.mpr (a.fixed ((rank_map _ a.conn).trans rk))
  rw [a.turn.names,father rk el root] at mark
  have m : a.q.order.R.Adj (a.turn.child u₁.val) a.ξ.val := mark
  have pp : c.L.parent (a.turn.child u₁.val) = some a.ξ.val :=
    (bs.join (bs.sub m)).resolve_right (by rw [rp]; simp)
  change c.L.anchor _ = _
  rw [Layout.anchor,bs.pair_time pp m,Layout.anchor,bs.root_time rp,setRoot,unlocked rk a.ξ.property]
  simp [chair,pin]

end
end CoulombR3.Section3.WindowTest
