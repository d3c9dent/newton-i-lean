import CoulombR3.Section3.KickRetention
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

lemma label_name (o : Orientation q) (j : Ed q) :
    label q j = s((o.child j).val,(o.father j).val) := by
  rw [label,o.names]; rfl

lemma token_prediction {P : GroupSystem n} {j l : Fin n} (s : ℝ)
    (e : LocalEdge P) (h : s(e.left,e.right) = s(j,l))
    (p : Prediction B P C e.left e.right (token P e.left e.right s)) :
    Prediction B P C j l (token P j l s) := by
  rcases Sym2.eq_iff.mp h with t|t
  · rw [t.1,t.2] at p; exact p
  have w := p.reverse
  rw [flip_token,t.1,t.2] at w
  exact w

include r₁ lit rel in
lemma Realizes.prediction (j : Ed q) (h : hard B A P (o.child j) (o.father j)) :
    Prediction B P C (o.child j) (o.father j) (v j,z₂.1 j) := by
  obtain ⟨_,st⟩ := lit.view.chart.restore H m
  obtain ⟨_,hn,hc,d₁,_⟩ := r₁.pay
  obtain ⟨L⟩ := st.window.lane P r₁.prefixes i d₁.valid
  have big : large B A (labels hn hc (label q j)) := by
    rw [label_name o]
    exact (convert_large r₁.prefixes hn hc st.ap (o.ne j)).mpr h
  have b := r₁.retains lit _ (edgeSet_mono r₁.span.2.1 j.property) hn hc big
  have eq : (v j,z₂.1 j) = token P (o.child j) (o.father j) (v j) := by
    have ne : j.val ∉ q.order.R.edgeSet := fun m => r₁.untagged lit o j h (r₁.pair_tag j m)
    rw [rel.kept _ b,datum,ite_eq_right (fun m => ne m.1)]; rfl
  rw [eq]
  apply token_prediction _ (labels hn hc (label q j))
  · rw [label_name o]
    exact labels_spec _ _ _ (by simpa using o.ne j)
  have pn : 1 ≤ P.N := by rw [r₁.physical_copy.size]; linarith [r₁.size]
  apply lit.emit r₁.prefixes L _ big
  all_goals
    have sub := r₁.span.2.1
    obtain ⟨t,tv,_,_,_,_,a⟩ := r₁
    have y := a.valid.time (label q j) (embedded (edges_iff.mpr (edgeSet_mono sub j.property)))
    have z : t (label q j) = v j := congrFun tv j
    rw [z] at y
  · exact y.1
  have g : Sized B U M A P.N := by rw [(physical d₁.phys.first).size]; exact lit.gate
  rcases y.2 with u|u
  · exact u.2.2 ⟨(centred L pn big).1,.inr (.inl big)⟩
  exact ((d_heavy _ g st.ap L big).not_ge u.2).elim

end
end CoulombR3.Section3.TreeVolume
