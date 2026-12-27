import CoulombR3.Section3.SeedLocked
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}






open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

open Restoration
variable {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
  {use : Set (Ed q)} {u : TreeVolume.Times q → H.verts → ℝ}
  {R : Set (State n × TreeVolume.Times q)} {f : State n × TreeVolume.Times q → ℝ≥0∞}
  {t₀ : H.verts → ℝ} {s : ℝ}

variable {ask : GroupSystem n → TreeVolume.Times q → Prop} {K : ℝ≥0∞}
    {E₀ : Set (Config (Ed q))} {M₀ r₀ : ℕ}

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}


variable {D : Full n} {b₁ η : ℝ} {R₁ : ℕ}
variable {I₀ : Full n} {f₀ : Sym2 (Fin n) → LocalEdge P}

variable {tree : q.tree.IsTree} {root : x₀ ∈ J.verts}
    {a : Ed q → RoughPin} {z : PhasePoint} {ρ : Ed q → Measure RoughPin}

def TimeLocal (J : H.coe.Subgraph) (u : TreeVolume.Times q → H.verts → ℝ) (x : H.verts) : Prop :=
  ∀ v w, (∀ e : Ed q, e.val ∈ J.edgeSet → v e = w e) → u v x = u w x

lemma zero_local : TimeLocal (q:=q) J (fun _ _ => 0) x₀ := fun _ _ _ => rfl

lemma pin_local (e : Core q J) :
    TimeLocal J (fun v _ => max (v e.val) 0) x₀ :=
  fun _ _ h => congrArg (fun t => max t 0) (h e.val e.property)

lemma same_anchor (lk : LocalLock q.order J) (snd : q.order.Sound r)
    (sub : q.order.forest ≤ q.tree) (root : x₀ ∈ J.verts) (fixed : q.order.z x₀ = x₀)
    (lt : TimeLocal J u x₀) {a' : Ed q → RoughPin} (eq : inner J a = inner J a') :
    anchorAt q x₀ i u F₀ S₀ a = anchorAt q x₀ i u F₀ S₀ a' := by
  have val : ∀ e : Ed q, e.val ∈ J.edgeSet → observedTimes a e = observedTimes a' e :=
    fun e he => congrArg Prod.fst (congrFun eq ⟨e,he⟩)
  have eq₀ : ∀ v : TreeVolume.Times q,
      (scene q i v (u v) F₀ S₀).L.anchor x₀ =
        max (setRoot q.order.blank q.order.R q.order.moves (putTimes q v) (u v) x₀) 0 := by
    intro v
    have b : Coordinates.Tree.Basis (scene q i v (u v) F₀ S₀).L q.order.forest q.order.R q.order.z
        (putTimes q v) (setRoot q.order.blank q.order.R q.order.moves (putTimes q v) (u v)) :=
      Coordinates.Tree.basis snd.ac snd.assign snd.sub snd.mt _ _
    rw [Layout.anchor,b.root_time (b.root_iff.mpr fixed)]
  unfold anchorAt
  rw [eq₀,eq₀,setRoot,setRoot]
  cases h : lock q.order.blank q.order.R q.order.moves x₀ with
  | none => simp [lt _ _ val]
  | some g =>
    have mem := lk.2.2 _ root g h
    have fg : g ∈ q.order.forest.edgeSet := by
      unfold lock at h
      split at h
      · rename_i t
        obtain ⟨x,y,w,p,_⟩ := t.choose_spec.2
        rw [← Option.some.inj h,← w]
        exact snd.blank.adj p
      contradiction
    let j : Ed q := ⟨g,edgeSet_mono sub fg⟩
    change max (pin (putTimes q (observedTimes a) (label q j))) 0 =
      max (pin (putTimes q (observedTimes a') (label q j))) 0
    rw [put_eq,put_eq,val j mem]

end
end CoulombR3.Section3.Specification
