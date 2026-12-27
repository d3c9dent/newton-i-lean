import CoulombR3.Section3.CoarseBlend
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

structure Panel (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M ε d Z D A C : ℝ) (k b n : ℕ) (data : RoughFieldData B.Tbar B.T) : Prop where
  lit : Light w B U M ε d Z D A C k b n
  ok : ∀ P : GroupSystem n, w.Prefixes B A P → Accurate w B A P
  fine : Fine w B U Z D k b n
  nn : 1 ≤ C
  law : UniformFees w B U A n
  hit : Reaches w B A n
  low : Low w B Z D A n
  paid : Ticket w B A C data.field n
  small : d ≤ 1/100
  fld : Kick.Field B data.field
  size : 3 ≤ (n:ℝ)
  pos : 0 < A

lemma field_model {a T : ℝ} (S : Background.Solution a T) : Kick.Field S.extended S.field := by
  refine ⟨fun _ _ => rfl,fun t h => ?_,rfl⟩
  have m : t ∉ Icc 0 T := fun v => h.not_ge v.1
  funext z
  simp [RoughFieldData.field,RoughFieldData.extend,m]

theorem install39 (cl : w.Clocks B U M) (cur : Curvature B)
    (e : w.Tiny ε) (s : Pins.Slots w.g w.ν d) (g : w.γ < Restoration.top w)
    (fld : Kick.Field B data.field) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D ≤ 1 → ∀ k b : ℕ,
    ∀ᶠ A : ℝ in 𝓝[>] 0, ∀ᶠ C : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
    Panel w B U M ε d Z D A C k b n data := by
  have small : d ≤ 1/100 := by
    have t := w.p.hlam_lt
    norm_num at t
    linarith [w.p.hnu_lt,s.d_lt (Nat.zero_le _),w.start]
  filter_upwards [surveys cl cur e s g, low w B] with Z z u
  intro D dp du k b
  filter_upwards [self_mem_nhdsWithin,z D dp du k b] with A ap l
  filter_upwards [eventually_ge_atTop (1:ℝ),emission w B U cl.one ap] with C cp em
  filter_upwards [l,em,tendsto_natCast_atTop_atTop.eventually (sized B U M ap),
    accurate w B ap, fine_fees w B U Z dp k b,uniform_fees w B U ap,reaches w B ap,
    u D dp A ap,ticket w B A cp data,eventually_ge_atTop 3] with n a t j ok f law h v b' hn
  exact ⟨⟨a,j,t⟩,ok,f,cp,law,h,v,b',small,fld,by exact_mod_cast hn,ap⟩

end
end CoulombR3.Section3.TreeVolume
