import CoulombR3.Section3.SeedTime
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

variable {G₀ : Config (Core q J) → ℝ≥0∞} {K₀ : ℝ≥0∞}

def focus (J : H.coe.Subgraph) (a : Config (Ed q)) : Config (Core q J) := (inner J a.1,a.2)

lemma focus_meas : Measurable (focus (q:=q) J) := by
  unfold focus inner
  fun_prop

def Major (r : Coordinates.Range) (q : Branch H) (J : H.coe.Subgraph) (ξ : J.verts)
    (cut : Option (Sym2 J.verts)) (o : Orientation q) (x : H.verts) (i : ℕ)
    (use : Set (Ed q)) (u : TreeVolume.Times q → H.verts → ℝ)
    (F₀ : Set (Sym2 (Fin n))) (S₀ : Set (Sym2 H.verts))
    (ask : GroupSystem n → TreeVolume.Times q → Prop) (f : State n × TreeVolume.Times q → ℝ≥0∞)
    (G₀ : Config (Core q J) → ℝ≥0∞) :=
  ∀ P v, ask P v → ∀ z, Related o x use v (scene q i v (u v) F₀ S₀)
    (TreeVolume.radius r H (.specified J ξ cut)) P z →
      f (history P 0,v) ≤ G₀ (focus J (TreeVolume.pack v z))

theorem project_major (a : Admits r B U bM ε d Z D₀ A b₀ k b i q (.specified J ξ cut) o use u F₀ S₀ τ R ask)
    (x : H.verts) (p : 0 < (n:ℝ)) (m : Measurable τ) (l : Measurable u) (h : MeasurableSet R)
    (hf : Measurable f)
    (major : Major r q J ξ cut o x i use u F₀ S₀ ask f G₀) :
    ∃ T E, MeasurableSet T ∧ T ⊆ R ∧ MeasurableSet E ∧
      payment B A τ o R f = payment B A τ o T f ∧
      Restriction r B U bM ε d Z D₀ A k b (.specified J ξ cut) o x F₀ use (anchorAt q x i u F₀ S₀) E ask ∧
      Admitted r B U bM ε d Z D₀ A b₀ k b i q (.specified J ξ cut) o x use u F₀ S₀ τ T f
        (E.indicator (G₀ ∘ focus J)) := by
  let c := code q (TreeVolume.radius r H (.specified J ξ cut))
  let g := picture o x use u i F₀ S₀
  have mc : Measurable c := code_meas ..
  have mg : Measurable g := picture_meas p l
  have : BorelSpace (Ed q → PhasePoint) := inferInstance
  have : BorelSpace (Ed q → Cell) := inferInstance
  have : BorelSpace ((Ed q → PhasePoint) × (Ed q → Cell)) := Prod.borelSpace
  have : BorelSpace (PhasePoint × (Ed q → PhasePoint) × (Ed q → Cell)) := Prod.borelSpace
  have : BorelSpace (TreeVolume.Times q × PhasePoint × (Ed q → PhasePoint) × (Ed q → Cell)) :=
    Prod.borelSpace
  obtain ⟨K,mk,sub,ae⟩ := project_core
    ((samples B (Fin n)).prod volume) h (mc.comp mg)
  let T := R ∩ (c ∘ g) ⁻¹' K
  have mt : MeasurableSet T := h.inter (mk.preimage (mc.comp mg))
  refine ⟨T,c ⁻¹' K,mt,inter_subset_left,mk.preimage mc,payment_congr p m h mt ?_ hf o A,?_,?_⟩
  · filter_upwards [ae] with z h
    exact (show z ∈ R ↔ z ∈ T from ⟨fun t => ⟨t,h t⟩,And.left⟩)
  · intro j z h
    obtain ⟨⟨y,v⟩,t,e⟩ := sub h
    obtain ⟨P,eq,_,r₁,_,test⟩ := a y v t
    have w : v = observedTimes j := congrArg Prod.fst e
    subst v
    have hit := (identify (o:=o) (x₀:=x) (use:=use) (s:=TreeVolume.radius r H (.specified J ξ cut)) r₁ eq
      (z:=observedData j z)).mp e.symm
    exact ⟨⟨P,i,b₀,u (observedTimes j),S₀,r₁,hit,rfl⟩,test⟩
  · intro y v t
    obtain ⟨P,eq,e,r₁,b₁,pr⟩ := a y v t.1
    refine ⟨P,eq,e,r₁,b₁,fun z rel => ?_⟩
    have mc' : c (TreeVolume.pack v z) = c (g (y,v)) := (identify r₁ eq).mpr rel
    have l : TreeVolume.pack v z ∈ c ⁻¹' K := by
      change c _ ∈ K
      rw [mc']; exact t.2
    rw [Set.indicator_of_mem l,Function.comp_apply]
    exact (congrArg (fun z => f (z,v)) eq.symm).le.trans (major P v pr z rel)
end
end CoulombR3.Section3.Specification
