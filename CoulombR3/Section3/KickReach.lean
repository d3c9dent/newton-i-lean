import CoulombR3.Section3.KickPlay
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
variable {v : Times q} {o : Orientation q} {r : Rows q x}
    {c : Scene H} {z₀ z₁ : Phases H.verts} {a₀ : State n} {s : ℝ}
    {l : Extra q x → Cell}

variable {use : Set (Ed q)} {u : Times q → H.verts → ℝ}
    {R : Set (State n × Times q)} {f : State n × Times q → ℝ≥0∞}
    {g : Config (Ed q) → ℝ≥0∞} {ρ : Ed q → RoughPin → ℝ≥0∞} {K : ℝ≥0∞}


variable {τ : State n → ℝ}

variable (r₁ : Realizes w B U M ε d Z D A b₀ k b i q m v t₀ F₀ S₀ P)

open Kick
variable {z₂ : Phases (Ed q) × PhasePoint} {j₀ i₀ : Fin n}
variable (lit : Light w B U M ε d Z D A C k b n)
    (rel : Related o x use v (scene q i v t₀ F₀ S₀) (TreeVolume.radius w H m) P z₂)

variable {L : RoughSpatialField} {F₁ : H.verts → ℝ → R3}
    {Y₁ : ∀ y, RoughLeg (Kick.span B) L.value (F₁ y)}
variable (run₁ : Played B P A C x o v z₂ L F₁ Y₁ ((scene q i v t₀ F₀ S₀).L.anchor x))

def rise (w : Coordinates.Range) (B : ExtendedBackground) (Z : ℝ) (k b : ℕ) :=
  Real.exp (Restoration.rate B*(w.variation Z k (buffer w b)*B.T+2))
def fees (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (D : ℝ) (n : ℕ) :=
  2*(100*D*Real.log n+1)*Kick.cost w n + (100*D*Real.log n)*(4*slip w B U n)

include r₁ lit rel run₁ in
theorem Played.reach (a : Accurate w B A P) (s₀ : s ∈ Icc 0 P.t₁) (y : H.verts) :
    delta P y (Y₁ y) s ≤ rise w B Z k b * fees w B U D n := by
  obtain ⟨_,hn,hc,data,_⟩ := r₁.pay
  obtain ⟨_,st⟩ := lit.view.chart.restore H m
  let c := scene q i v t₀ F₀ S₀
  obtain ⟨W,h⟩ := (r₁.span.2.2.connected x y).exists_isPath
  let f : ℕ → H.verts := W.getVert
  let times := fun r => pin (tick v (f r) (f (r+1)))
  have inj : InjOn f (Iic W.length) := h.getVert_injOn
  have j (l) (hl : l < W.length) : q.tree.Adj (f l) (f (l+1)) := W.adj_getVert_succ hl
  have adj (l) (hl : l < W.length) : H.Adj (f l) (f (l+1)) := r₁.span.2.1 (j l hl)
  have size : W.length ≤ (edges H.coe).card := by
    rw [← Finset.card_range W.length]
    exact Finset.card_le_card_of_injOn (linkAt f)
      (fun i hi => edges_iff.mpr (adj i (Finset.mem_range.mp hi))) (no_repeat inj)
  have pn : 1 < (n:ℝ) := by linarith [r₁.size]
  have ns := (Nat.cast_le (α:=ℝ) |>.mpr size).trans (graph_size pn st.dp data.chosen)
  have tr : pathVar W.length times ≤ w.variation Z k (buffer w b)*B.T :=
    data.tracks _ (fun i => (f i).val) (fun _ hi _ hj e => inj hi hj (Subtype.ext e)) adj
  have nn : 0 ≤ pathVar W.length times := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have t (l) (hl : l < W.length) : times l ∈ Icc 0 P.t₁ := by
    unfold times
    rw [tick_edge (j _ hl)]
    exact (r₁.timing _).2.2
  have z : delta P (f 0) (Y₁ (f 0)) (c.L.anchor x) = 0 := by
    rw [show f 0 = x from W.getVert_zero]
    exact Played.start rel run₁
  have slip0 := slip_nn w B U n
  have e := Kick.spread (B:=B) (k:=W.length) (fun l s => delta P (f l) (Y₁ (f l)) s)
    times (by positivity : 0 ≤ 4*slip w B U n) (cost_nn w n) (nn.trans tr)
    (r₁.ends.trans B.hT_le_one) (show c.L.anchor x ∈ Icc 0 P.t₁ from ⟨le_max_right ..,r₁.fits _⟩)
    s₀ t tr z (fun _ _ _ => delta_nn ..)
    (fun i _ hs _ ht => advance _ run₁.field (run₁.signal (f i)) r₁.prefixes hn hc st.ap a hs ht)
    (fun i hi => Played.next r₁ lit rel run₁ (j i hi))
  rw [show f W.length = y from W.getVert_length] at e
  refine e.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  unfold fees
  have yp := cost_nn w n
  gcongr

end
end CoulombR3.Section3.TreeVolume
