import CoulombR3.Section3.VolumeTag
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

def compactSlow (U : Pins.Calibration) (N ν r q : ℝ) :=
  1 ≤ U.Θ*(N*r*slowScale N ν^2) ∧ q ≤ U.Cq*slowScale N ν

lemma small_radius (L : Lane P B U w.p A d M) (e : LocalEdge P)
    (a : e.initialScale ≤ slowScale P.N w.p.nu) (ht : s ∈ Icc 0 P.t₁) :
    compactSlow U P.N w.p.nu (P.r e.left e.right s) (P.qScale e.left e.right s) := by
  obtain ⟨F,h,_⟩ := (L.tests.fusion _ a).2.2.2.2.1
  rw [L.shared] at h
  obtain ⟨q,_,_,c,t,_,p⟩ := U.peak_fits h
  have f := q.le.trans a
  have y := (F.hq s ht).2
  rw [c] at y
  have x : 0 < F.p := F.hsep _ F.htau
  have qp := F.hQ
  have pn := P.hN
  have tp := U.ht
  have cp := zero_lt_one.trans_le U.hq
  have h₁ := (div_le_iff₀ (by positivity : 0 < P.N*F.p*F.Q^2)).mp t
  have h₂ := p _ ht
  have y' := x.trans_le h₂
  exact ⟨h₁.trans (by gcongr),y.trans (by gcongr)⟩

include r₁ in
lemma Realizes.fusion (a : Charts w B U M ε d Z D A k b n)
    (o : Orientation q) (j : Ed q) (h : tagged F₀ q j) (ht : s ∈ Icc 0 P.t₁) :
    compactSlow U P.N w.p.nu (P.r (o.child j) (o.father j) s)
      (P.qScale (o.child j) (o.father j) s) := by
  obtain ⟨C,z⟩ := a.restore H m
  obtain ⟨l⟩ := z.window.lane P r₁.prefixes 0 (Nat.zero_le _)
  rw [w.initial] at l
  obtain ⟨_,hn,hc,_⟩ := r₁.pay
  have e := (r₁.tags hn hc j).mp h
  rw [o.names] at e
  let i₀ := (o.child j).val
  let j₀ := (o.father j).val
  have r := small_radius (w:=w) l (labels hn hc s(i₀,j₀)) e ht
  rcases Sym2.eq_iff.mp (labels_spec hn hc s(i₀,j₀) (by simpa using o.ne j)) with f|f
  · rw [f.1,f.2] at r; exact r
  rw [f.1,f.2,P.r_symm j₀ i₀,P.qScale_symm j₀ i₀] at r
  exact r

end
end CoulombR3.Section3.TreeVolume
