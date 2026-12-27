import CoulombR3.Section3.VolumeCharts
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
variable {S : Set (Phases H.verts)} {p h : Phases H.verts → ℝ≥0∞}

theorem Charts.slice (a : Charts w B U M ε d Z D A k b n)
    (hS : MeasurableSet S) (hp : Measurable p) (hh : Measurable h)
    (live : ∀ z ∈ S, ∃ P : GroupSystem n, history P 0 = fill a₀ z ∧
      Realizes w B U M ε d Z D A b₀ k b i q m v t₀ F₀ S₀ P ∧
      ∀ y, Raw o r v (scene q i v t₀ F₀ S₀) (radius w H m) P y → p z ≤ h y) :
    (∫⁻ z in S, p z) ≤ Price w B Z k b * ∫⁻ y, h y := by
  rcases S.eq_empty_or_nonempty with l|⟨z,hz⟩
  · simp [l]
  obtain ⟨P,_,u,_⟩ := live z hz
  let c := scene q i v t₀ F₀ S₀
  let s := radius w H m
  let f := c.L.measure a₀
  have reg : Regular (H:=H) c.L a₀ S := by
    refine (a.reg H c u.pay.1 a₀).mono ?_
    intro y hy
    obtain ⟨Q,e,v,_⟩ := live y hy
    obtain ⟨_,hn,hc,x,b⟩ := v.pay
    exact ⟨Q,hn,hc,e,x,b⟩
  let e := split q x
  let R := fun z l => ∃ Q : GroupSystem n, history Q 0 = fill a₀ z ∧
    Realizes w B U M ε d Z D A b₀ k b i q m v t₀ F₀ S₀ Q ∧ cells o r s v Q l ∧
    ∀ y, Raw o r v c s Q y → p z ≤ h y
  have eq := ((preserves q x).symm e).lintegral_comp hh
  rw [← eq]
  refine kernel (L:=lengthFee w B Z k b) (f:=f) (h:=fun a => h (e.symm a))
    e (preserves q x) hS hp (hh.comp e.symm.measurable) reg.1 reg.2 (a.pos H m)
    (r.number u.sound u.span.2.1) R ?_ ?_ ?_
  · intro y hy
    obtain ⟨Q,d,j,h⟩ := live _ hy
    exact ⟨_,Q,d,j,(fun _ => rfl : cells o r s v Q (fun j => cell s (truth o v Q (r.bridge j)))),h⟩
  · obtain ⟨_,t⟩ := a.restore H m
    rintro y _ y' _ g l ⟨Q,d,v',f,_⟩ ⟨Q',d',v'',f',_⟩
    exact diameter v' v'' d d' t a.cur g f f'
  rintro y _ l ⟨Q,d,j,m',pay⟩ z hz
  let z₁ := e.symm ((e (f y)).1,z)
  have back : e z₁ = ((e (f y)).1,z) := e.apply_symm_apply _
  apply pay z₁
  constructor
  · intro i u
    have eq₀ : z₁ i = f y i :=
      congrFun (congrArg Prod.fst back) (⟨i,u⟩ : Fixed q x)
    exact eq₀.trans (read_eq d j.physical_copy j.fits i)
  intro u
  have eq₀ : z₁ u.val = z u := congrFun (congrArg Prod.snd back) u
  exact (congrArg (cell s) eq₀).trans ((hz u).trans (m' u).symm)

end
end CoulombR3.Section3.TreeVolume
