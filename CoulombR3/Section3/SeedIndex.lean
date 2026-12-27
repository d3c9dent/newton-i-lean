import CoulombR3.Section3.SeedApply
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

variable {a : Route r H} {T : Set (Pins.Times n)} {v₀ : Pins.Request n} {W : ℝ}

variable {b₂ : ℝ≥0∞}

variable {O : Observation r B A D₀ Z M₀ n}

variable {p₁ : Seat a} {G₀ : Config (Core a.q a.J) → ℝ≥0∞}
    {b₃ : ℕ} {R' : Set (State n × TreeVolume.Times a.q)}

variable {θ : ℝ} {D₁ : ℝ≥0∞} {r₁ : ℕ}
attribute [local irreducible] Coordinates.Range.g

variable {tree : q.tree.IsTree} {inside : x₀ ∈ J.verts}
    {C : ℝ} {L₀ : RoughSpatialField} {σ : Finset (Ed q)} {a₀ a₁ y₀ : H.verts}
    {data : RoughFieldData B.Tbar B.T}

variable {sub : (twig q J).IsTree} {root i₀ i₁ i₂ : J.verts} {G₁ : SimpleGraph J.verts}
    {p₀ : H.verts → RoughPin} {p₃ : J.verts → RoughPin} {z₀ : PhasePoint}
open Kick

variable {x : J.verts}

variable {ν : Ed q → Measure RoughPin} {ν₁ : H.verts → Measure RoughPin}
variable (held : Held tree J) (away : Away o root.val)

abbrev Under (x : J.verts) := {v : J.verts // v ≠ x}

def coreIndex (held : Held tree J) (away : Away o root.val) : Core q J ≃ Under root where
  toFun j := ⟨⟨o.child j.val,(internal_iff held away root.2 _).mp j.2⟩,
    fun h => away.ne j.val (congrArg Subtype.val h)⟩
  invFun y := ⟨incoming tree root.val ⟨y.val.val,fun h => y.2 (Subtype.ext h)⟩,by
    apply (internal_iff held away root.2 _).mpr
    rw [(away.endpoints tree _).1]
    exact y.val.2⟩
  left_inv j := Subtype.ext ((index tree away).symm_apply_apply j.val)
  right_inv y := Subtype.ext (Subtype.ext (away.endpoints tree ⟨y.val.val,fun h => y.2 (Subtype.ext h)⟩).1)

def relay (free : J.verts → Prop) [DecidablePred free]
    (fixed : {y // ¬free y} → RoughPin) (a : Subtype free → RoughPin) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : J.verts => RoughPin) free).symm (a,fixed)

lemma relay_m (free : J.verts → Prop) [DecidablePred free]
    (fixed : {y // ¬free y} → RoughPin) :
    Measurable (relay free fixed) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : J.verts => RoughPin) free).symm.measurable.comp
    (measurable_id.prodMk measurable_const)

lemma relay_at (free : J.verts → Prop) [DecidablePred free]
    (fixed : {y // ¬free y} → RoughPin) (a : Subtype free → RoughPin) :
    (∀ y : Subtype free, relay free fixed a y = a y) ∧
    (∀ y : {y // ¬free y}, relay free fixed a y = fixed y) := by
  have h := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : J.verts => RoughPin) free).apply_symm_apply
    (a,fixed)
  exact ⟨congrFun (congrArg Prod.fst h),congrFun (congrArg Prod.snd h)⟩


def replant (held : Held tree J) (away : Away o root.val) (a : PinsIn q J) :=
  relay (fun y => y ≠ root) (fun _ => 0) (MeasurableEquiv.piCongrLeft
    (fun _ : Under root => RoughPin) (coreIndex held away) a)

include held away
lemma replant_at (a : Ed q → RoughPin) (y : J.verts) :
    replant held away (inner J a) y = plant tree away a y.val := by
  by_cases t : y = root
  · subst y
    rw [plant_zero]
    exact (relay_at (fun y => y ≠ root) (fun _ => 0) _).2 ⟨root,not_not.mpr rfl⟩
  let e := coreIndex held away
  let v : Under root := ⟨y,t⟩
  let f := MeasurableEquiv.piCongrLeft (fun _ : Under root => RoughPin) e
  have l := ((relay_at (fun y => y ≠ root) (fun _ => 0) (f (inner J a))).1 (e (e.symm v))).trans
    (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Under root => RoughPin) e _ _)
  have k : plant tree away a (e (e.symm v)).val.val = inner J a (e.symm v) :=
    plant_at tree away a (e.symm v).val
  rw [e.apply_symm_apply] at l k
  exact l.trans k.symm

lemma replant_mp (ν : Ed q → Measure RoughPin) [∀ j, IsFiniteMeasure (ν j)] :
    MeasurePreserving (replant held away) (internalFee J ν)
      (Measure.pi (fun y : J.verts => assign tree root.val ν y.val)) := by
  let D := fun y : J.verts => y ≠ root
  let u := fun _ : {y // ¬ D y} => (0 : RoughPin)
  let μ := fun y : J.verts => assign tree root.val ν y.val
  let e := coreIndex held away
  let f := MeasurableEquiv.piCongrLeft (fun _ : Under root => RoughPin) e
  have v (y : Under root) : μ y = ν (e.symm y).val := by
    have l : y.val.val ≠ root.val := fun h => y.2 (Subtype.ext h)
    unfold μ assign
    rw [dite_eq_left l]
    rfl
  let ins (y : J.verts) : IsFiniteMeasure (μ y) := by
    unfold μ assign; split <;> infer_instance
  have t : (fun j => μ (e j)) = (fun j : Core q J => ν j.val) := by
    funext j
    rw [v,e.symm_apply_apply]
  have mp := measurePreserving_piCongrLeft (fun y : Under root => μ y) e
  rw [t] at mp
  have f₁ : MeasurePreserving f (internalFee J ν) (Measure.pi (fun y : Under root => μ y)) := mp
  have g : MeasurePreserving (relay D u) (Measure.pi (fun y : Under root => μ y)) (Measure.pi μ) := by
    refine ⟨relay_m D u,Measure.ext fun E mE => ?_⟩
    rw [Measure.map_apply (relay_m D u) mE]
    have k := roughPi_apply_fixed μ D u mE
    have eq : (fun y => if h : D y then μ y else Measure.dirac (u ⟨y,h⟩)) = μ := by
      funext y
      by_cases h : y = root
      · subst y; simp [μ,assign,D,u]
      rw [dite_eq_left (show D y from h)]
    rw [eq] at k
    exact k.symm
  exact g.comp f₁

end
end CoulombR3.Section3.Specification
