import CoulombR3.Section3.SeedPath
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

def closed (J : H.coe.Subgraph) (σ : Finset (Ed q)) :=
  ∀ i ∈ J.verts, ∀ j, (flags σ).Adj i j → j ∈ J.verts
abbrev shrink (J : H.coe.Subgraph) (σ : Finset (Ed q)) :=
  (flags σ).comap (Subtype.val : J.verts → H.verts)

lemma closed_of_evidence (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    {e₀ : Ed q → RoughPin}
    (ev : Evidence r B U bM ε d Z D₀ A k b (.specified J ξ cut) o x₀ F₀ use e₀ z₀ s)
    (u : Marked B ev.system A o σ) : closed J σ := by
  intro x r₁ y a
  obtain ⟨_,_,hn,hc,k₁,_,_⟩ := ev.earlier
  have t : SeedInfo r B A ev.base k hn hc J cut := k₁.permit
  obtain ⟨I,η,l,done⟩ := t.done
  have end₁ := transfer_seed J r.ha done
  have adj := ev.earlier.span.2.1 (flags_le σ a)
  have e : s(x,y) ∈ J.edgeSet := by
    by_contra n₀
    apply end₁.2.1 (J ⊔ H.coe.subgraphOfAdj adj)
    refine .inl ⟨x,r₁,y,adj,n₀,?_,rfl⟩
    have p : 1 ≤ ev.system.N := by rw [ev.earlier.physical_copy.size]; linarith [panel.size]
    change ev.system.N^η < Pins.weight B A (labels hn hc s(x.val,y.val))
    rw [physical_price ev.earlier.prefixes hn hc panel.pos (fun e => a.ne (Subtype.ext e))]
    exact (Real.rpow_le_rpow_of_exponent_le p (by linarith : η ≤ 7/10)).trans_lt (u.heavy a)
  exact J.edge_vert (show J.Adj y x from (show J.Adj x y from e).symm)

lemma twig_child :
    roughChild (twig q J) sub root (shrink J σ) i₀ i₁ ↔
      roughChild q.tree tree root.val (flags σ) i₀.val i₁.val := by
  constructor
  · rintro ⟨d,h,m⟩
    have l := d
    rw [twig_dist tree sub] at l
    exact ⟨l,(twig_parent tree sub root i₁ d l).symm.trans (congrArg Subtype.val h),m⟩
  rintro ⟨d,h,m⟩
  have l := d
  rw [← twig_dist tree sub root i₁] at l
  exact ⟨l,Subtype.ext ((twig_parent tree sub root i₁ l d).trans h),m⟩

def drive (B : ExtendedBackground) (sub : (twig q J).IsTree)
    (root : J.verts) (G₁ : SimpleGraph J.verts) :=
  roughIncident (twig q J) sub root G₁ (fun _ => force n B.T)
    (a:=-B.Tbar) (b:=B.T) (fun _ p => (force_int _ _ p).integrableOn)

lemma shrink_matches (J : H.coe.Subgraph) (m : Matches (flags σ)) :
    Matches (shrink J σ) := fun _ _ _ a b => Subtype.ext (m a b)

lemma drive_eq (cl : closed J σ) (m : Matches (flags σ))
    (t : ∀ y, p₃ y = p₀ y.val) (y : J.verts) :
    (drive B sub root (shrink J σ) p₃).force y =
      (running B tree root.val σ p₀).force y.val := by
  by_cases e : ∃ i, roughChild q.tree tree root.val (flags σ) y.val i
  · obtain ⟨i,h⟩ := e
    let j : J.verts := ⟨i,cl y.val y.2 i h.choose_spec.2⟩
    have a := roughIncident_signs q.tree tree root.val (flags σ) (fun _ => force n B.T)
      (a:=-B.Tbar) (b:=B.T) (fun _ p => (force_int _ _ p).integrableOn) (fun l u => m l u) p₀ h
    have b := roughIncident_signs (twig q J) sub root (shrink J σ) (fun _ => force n B.T)
      (a:=-B.Tbar) (b:=B.T) (fun _ p => (force_int _ _ p).integrableOn)
      (fun l u => shrink_matches J m l u) p₃ ((twig_child (i₁:=j) (sub:=sub)).mpr h)
    exact b.1.trans ((congrArg (fun v => -force n B.T v) (t j)).trans a.1.symm)
  have v : ¬∃ i, roughChild (twig q J) sub root (shrink J σ) y i :=
    fun ⟨i,h⟩ => e ⟨_,twig_child.mp h⟩
  have r₁ : (∃ i, roughChild (twig q J) sub root (shrink J σ) i y) ↔
      ∃ i, roughChild q.tree tree root.val (flags σ) i y.val := by
    constructor
    · exact fun ⟨i,h⟩ => ⟨_,twig_child.mp h⟩
    rintro ⟨i,h⟩
    exact ⟨⟨i,cl _ y.2 _ h.choose_spec.2.symm⟩,twig_child.mpr h⟩
  simp only [drive,running,roughIncident,dite_eq_right v,dite_eq_right e,r₁,t]

end
end CoulombR3.Section3.Specification
