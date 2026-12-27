import CoulombR3.Section3.CoarsePlans
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

open Kick
variable {o : Orientation q} {v : Times q} {use : Set (Ed q)} {cp : 1 ≤ C}

variable {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
    {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}

variable {a₁ b₁ y₁ y₂ : H.verts}
open Section2.Reduction

variable {J₁ : Board q x} {ask short : H.verts → H.verts → Prop}
  {data : RoughFieldData B.Tbar B.T}

variable {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
    {M₀ r₀ : ℕ} {free : H.verts → Prop}

theorem ticket (w : Coordinates.Range) (B : ExtendedBackground) (A : ℝ)
    (cp : 1 ≤ C) (data : RoughFieldData B.Tbar B.T) :
    ∀ᶠ n in atTop, Ticket w B A C data.field n := by
  have cm : 1 ≤ ceiling w B A := le_max_left ..
  have ab : 1 ≤ constant w B A := le_max_left ..
  have h : 0 < budget w B C :=
    (zero_lt_one.trans_le cp).trans_le (budget_le w B cp).2.2
  have early := proposition_2_6_rough_edges.{0} cm data (extent_pos w B) h ab
    (by norm_num : (0:ℝ) ≤ 3)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually early] with n h
  obtain ⟨one,many⟩ := h
  constructor
  · intro H q tree x σ free dec a b u p s₁ μ law z fixed
    let := law.finite
    obtain ⟨m,pr,dom⟩ := law.density tree
    let := pr
    have dm : ∀ y, 0 < q.tree.dist x y → μ y ≤
        ENNReal.ofReal (constant w B A * Real.log n ^ (3:ℝ)) •
        FreePin.ref B.Tbar B.T (extent w B) (m y) := by
      norm_num [fee] at dom ⊢
      exact dom
    have test : Long tree free a b ∨
        ((∀ y, roughPathPin q.tree tree x s(a,b) y → free y) ∧
        (chordCycleLen q.tree s(a,b) ≤ 300 → roughOneHard q.tree tree x (flags σ) s(a,b))) := by
      by_cases l : Long tree free a b
      · exact .inl l
      exact .inr ⟨p.2.2.resolve_left l,fun e => s₁.2 _ _ ⟨rfl,rfl⟩ ⟨l,e⟩⟩
    have k := one q.tree tree x a b p.1 p.2.1 free fixed u (flags σ)
      (fun e f => s₁.1 e f) (fun _ => force n B.T)
      (fun _ p => (force_int _ _ p).integrableOn) (fun _ => force_m _ _)
      z μ m law.mass dm (good w B C tree x σ) (good_m w B C tree x σ)
      (fun _ => Kick.speed n) (fun _ => speed_m n) (power_support w B C tree x σ)
      (fun l y a g => law.inv tree σ l y a g) (power_pin cp w B tree x σ)
      (power_kick cp w B tree x σ) (fun _ _ _ g z _ _ => Kick.equiv g n B.T z)
      test
    unfold cost39
    rw [Nat.cast_one,mul_one]
    refine le_trans (measure_mono ?_) k.2
    intro y m₁
    change _ ∈ (solo tree x σ free a b).event w B C data.field z at m₁
    have t := m₁.2 a b ⟨rfl,rfl⟩
    exact ⟨m₁.1,t.1,fun h j => t.2 ⟨h,j⟩⟩
  intro H q tree x σ r M₀ J p s₁ μ law z
  obtain ⟨r₁,c,P,f,hp⟩ := p
  let := law.finite
  obtain ⟨m,pr,dom⟩ := law.density tree
  let := pr
  have dm : ∀ y, 0 < q.tree.dist x y → μ y ≤
      ENNReal.ofReal (constant w B A * Real.log n ^ (3:ℝ)) •
      FreePin.ref B.Tbar B.T (extent w B) (m y) := by
    norm_num [fee] at dom ⊢
    exact dom
  have k := many q.tree tree x P r₁ f J hp c (flags σ)
      (fun e f => s₁.1 e f) (fun _ => force n B.T)
      (fun _ p => (force_int _ _ p).integrableOn) (fun _ => force_m _ _)
      z μ m law.mass dm (good w B C tree x σ) (good_m w B C tree x σ)
      (fun _ => Kick.speed n) (fun _ => speed_m n) (power_support w B C tree x σ)
      (fun l y a g => law.inv tree σ l y a g) (power_pin cp w B tree x σ)
      (power_kick cp w B tree x σ) (fun _ _ _ g z _ _ => Kick.equiv g n B.T z)
      (fun a b m s => s₁.2 a b m s)
  exact k.2

end
end CoulombR3.Section3.TreeVolume
