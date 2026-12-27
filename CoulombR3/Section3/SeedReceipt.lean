import CoulombR3.Section3.SeedEnvelope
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

def Covers (r : Coordinates.Range) (m : Mode H) (o : Orientation q) (x : H.verts) (use : Set (Ed q))
    (u : TreeVolume.Times q → H.verts → ℝ) (i : ℕ) (F₀ : Set (Sym2 (Fin n)))
    (S₀ : Set (Sym2 H.verts)) (G₁ : Config (Ed q) → ℝ≥0∞)
    (f : State n × TreeVolume.Times q → ℝ≥0∞) :=
  ∀ P v, Realizes r B U bM ε d Z D₀ A b₀ k b i q m v (u v) F₀ S₀ P →
    ∀ x₁ : ℝ≥0∞, (∀ z, Related o x use v (scene q i v (u v) F₀ S₀)
      (TreeVolume.radius r H m) P z → x₁ ≤ G₁ (TreeVolume.pack v z)) →
        x₁ ≤ f (history P 0,v)

variable {G₁ : Config (Ed q) → ℝ≥0∞}

set_option maxHeartbeats 2600000 in
theorem receipt (μ : Measure (Config (Ed q))) [SFinite μ]
    (a : Admits r B U bM ε d Z D₀ A b₀ k b i q m₀ o use u F₀ S₀ τ R ask)
    (x : H.verts) (p : 0 < (n:ℝ)) (m : Measurable τ) (l : Measurable u)
    (h : MeasurableSet R) (mG : Measurable G₁) :
    ∃ f T E g, Measurable f ∧ MeasurableSet T ∧ MeasurableSet E ∧ Measurable g ∧
      Covers (B:=B) (U:=U) (bM:=bM) (ε:=ε) (d:=d) (Z:=Z) (D₀:=D₀) (A:=A) (b₀:=b₀)
        (k:=k) (b:=b) r m₀ o x use u i F₀ S₀ G₁ f ∧
      payment B A τ o R f = payment B A τ o T f ∧
      Restriction r B U bM ε d Z D₀ A k b m₀ o x F₀ use (anchorAt q x i u F₀ S₀) E ask ∧
      Admitted r B U bM ε d Z D₀ A b₀ k b i q m₀ o x use u F₀ S₀ τ T f g ∧
      g ≤ᵐ[μ] E.indicator G₁ := by
  let c := code q (TreeVolume.radius r H m₀)
  let w := picture o x use u i F₀ S₀
  have mc : Measurable c := code_meas ..
  have mw : Measurable w := picture_meas p l
  have : BorelSpace (Ed q → PhasePoint) := inferInstance
  have : BorelSpace (Ed q → Cell) := inferInstance
  have : BorelSpace ((Ed q → PhasePoint) × (Ed q → Cell)) := Prod.borelSpace
  have : BorelSpace (PhasePoint × (Ed q → PhasePoint) × (Ed q → Cell)) := Prod.borelSpace
  have : BorelSpace (TreeVolume.Times q × PhasePoint × (Ed q → PhasePoint) × (Ed q → Cell)) :=
    Prod.borelSpace
  obtain ⟨g,mg,t,cl⟩ := envelope μ mc mG
  let f := g ∘ c ∘ w
  have mf : Measurable f := mg.comp (mc.comp mw)
  obtain ⟨T,E,mt,_,me,eq,test,v⟩ := a.project x p m l h mf
  refine ⟨f,T,E,E.indicator (g ∘ c),mf,mt,me,(mg.comp mc).indicator me,?_,eq,test,?_,?_⟩
  · intro P v r₁ x₁ b
    apply cl
    rintro ⟨j,z⟩ e
    have eq : observedTimes j = v := congrArg Prod.fst e
    subst v
    exact b (observedData j z) ((identify r₁ rfl).mp e)
  · intro y v₁ h
    obtain ⟨P,b,d,r₁,f₁,h₁⟩ := v _ _ h
    refine ⟨P,b,d,r₁,f₁,fun z rel => ?_⟩
    have e : TreeVolume.pack v₁ z ∈ E := by
      by_contra hn
      have u := h₁ z rel
      rw [Set.indicator_of_notMem hn] at u
      exact one_ne_zero (le_bot_iff.mp u)
    have eq : c (TreeVolume.pack v₁ z) = c (w (y,v₁)) := (identify r₁ b).mpr rel
    rw [Set.indicator_of_mem e,comp_apply,eq]
    exact le_rfl
  filter_upwards [t] with y s
  by_cases k : y ∈ E <;> simp [k,s]

end
end CoulombR3.Section3.Specification
