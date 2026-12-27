import CoulombR3.Section3.VolumePayment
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

def bridges (q : Branch H) := (Finset.univ.filter (lost q)).card
def charge (q : Branch H) (K : ℝ≥0∞) (e : Ed q) :=
  ENNReal.ofReal (n:ℝ)⁻¹ * if lost q e then K else 1
def expense (q : Branch H) (K : ℝ≥0∞) :=
  ENNReal.ofReal (n:ℝ)⁻¹ ^ Fintype.card (Ed q) * K ^ bridges q

lemma charges (q : Branch H) (K : ℝ≥0∞) : (∏ e, charge q K e) = expense q K := by
  unfold charge expense bridges
  rw [Finset.prod_mul_distrib,← Finset.prod_filter]
  simp

def Admitted (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M ε d Z D A b₀ : ℝ) (k b i : ℕ) (q : Branch H) (m : Mode H)
    (o : Orientation q) (x : H.verts) (use : Set (Ed q)) (u : Times q → H.verts → ℝ)
    (F₀ : Set (Sym2 (Fin n))) (S₀ : Set (Sym2 H.verts)) (τ : State n → ℝ)
    (R : Set (State n × Times q)) (f : State n × Times q → ℝ≥0∞)
    (g : Config (Ed q) → ℝ≥0∞) :=
  ∀ y v, (y,v) ∈ R → ∃ P : GroupSystem n, history P 0 = y ∧ τ y = P.t₁ ∧
    Realizes w B U M ε d Z D A b₀ k b i q m v (u v) F₀ S₀ P ∧
    Fits o use v (scene q i v (u v) F₀ S₀) ∧
    ∀ z, Related o x use v (scene q i v (u v) F₀ S₀) (radius w H m) P z → f (y,v) ≤ g (pack v z)

theorem Charts.invest (a : Charts w B U M ε d Z D A k b n)
    (mt : Measurable τ) (mr : MeasurableSet R) (mp : Measurable f) (mg : Measurable g)
    (root : q.order.z x = x)
    (live : Admitted w B U M ε d Z D A b₀ k b i q m o x use u F₀ S₀ τ R f g)
    (md : ∀ e, Measurable (ρ e)) (fin : ∀ e y, ρ e y ≠ ⊤)
    (cost : ∀ (P : GroupSystem n) (v : Times q) (z : Phases (Ed q) × PhasePoint),
      τ (history P 0) = P.t₁ →
      Realizes w B U M ε d Z D A b₀ k b i q m v (u v) F₀ S₀ P →
      Fits o use v (scene q i v (u v) F₀ S₀) →
      Related o x use v (scene q i v (u v) F₀ S₀) (radius w H m) P z →
      ∀ e, priceAt B A τ o e (history P 0,v) ≤ charge q K e * ρ e (v e,z.1 e)) :
    payment B A τ o R f ≤ cap B ^ Fintype.card H.verts * Price w B Z k b *
      (expense q K * integrate (pinLaw ρ) g) := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := a.large; omega)
  rw [payment_eq pn B A mt o mr mp,←integrate_eq md fin mg]
  apply a.bundle (b₀:=b₀) (i:=i) (m:=m) (o:=o) (use:=use) (u:=u) (F₀:=F₀) (S₀:=S₀)
    mr (weighed_meas pn B A mt o mp) (measurable_const.mul (charged md mg)) root
  intro y v h
  obtain ⟨P,rfl,t,r,l,s⟩ := live y v h
  refine ⟨P,rfl,r,l,?_⟩
  intro z e
  have p := Finset.prod_le_prod (s:=Finset.univ) (fun j _ => cost P v z t r l e j)
  rw [Finset.prod_mul_distrib,charges] at p
  unfold weighed chargePins
  simp only [Pi.mul_apply,←mul_assoc]
  exact mul_le_mul' p (s z e)

end
end CoulombR3.Section3.TreeVolume
