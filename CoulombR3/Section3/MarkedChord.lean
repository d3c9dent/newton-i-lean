import CoulombR3.Section3.MarkedFloor
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment
open Spread VelocityTest Anchor Reduction Coordinates

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (s₀ : Sample n (minR r B) (sizeR r B) B.T B.Tbar A) (bd : TreeVolume.Bounded r B A n)
    {τ u₁ J₂ F Y₁ : ℝ}


open Residence
namespace Paper

variable {μ τ₀ : ℝ} {X Y₁' : ℝ → PhasePoint} {I₀ D₁ : Full n} {S₀ : Finset (Sym2 (Fin n))}
    {a₁ a₂ : ℝ} {e : LocalEdge P}
    (occ : Occurrence r B A b₀ η a₁ a₂ k hn hc I₀ D₁ S₀)

def trunk (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (n : ℕ) :=
  ENNReal.ofReal (freight r B A n)
def cost (r : Coordinates.Range) (B : ExtendedBackground) (A μ : ℝ) (n : ℕ) :=
  FirstEquality.power n (exponent r μ)*trunk r B A n

lemma true_radius {u v : Fin n} (ok : Residence.Room r B U A μ n) (p : Facts r B U A P)
    (l : name e = s(u,v)) (w : ordinary B A μ e) (ht : t ∈ Icc (-B.Tbar) P.t₁) :
    Residence.base μ n ≤ ‖(realPhase P u v t).1‖ := by
  have x : pin t ∈ Icc 0 P.t₁ := ⟨le_max_right .., max_le ht.2 p.start.2⟩
  have m := ok.enough
  rw [←(physical p.pr.first).size] at m ⊢
  have g := ((le_mul_of_one_le_left (by unfold Residence.base;positivity [P.hN])
    (rawC_one B r)).trans m).trans (ok.radius p w x)
  rcases same_at l with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] at g
  · exact g
  unfold GroupSystem.r at g
  rw [norm_sub_rev] at g
  exact g

variable (c : Residence.Control r B U A (Paper.limit r B) μ C n)
include vc s₀ bd c in
theorem chord (g : loose a pair)
    (nz : timeCharge a B A hn hc pair t ≠ 0)
    (e₀ : name e = side a pair) (low : (n:ℝ)^(-(4*r.α)) ≤ Section3.weight B A e)
    (lt : ordinary B A μ e)
    (x : Admit B P μ (code a pair.1) X) (y : Admit B P μ (code a pair.2) Y₁') :
    t ∈ Icc (-B.Tbar) P.t₁ ∧ Permit P (code a pair.1) (code a pair.2)
      (Paper.limit r B) (X t - Y₁' t) (timeCharge a B A hn hc pair t) (cost r B A μ n) := by
  obtain ⟨u,price,h,eq⟩ := chord_rate vc s₀ bd g nz
  have f := c.room.basic P vc.1.phys
  have sz := (physical f.pr.first).size
  have m := true_radius c.room f (u:=code a pair.1) (v:=code a pair.2) e₀ lt u
  have hp := zero_le_one.trans s₀.paid
  have ku : sizeR r B+6 ≤ opening r B (sizeR r B) :=
    by linarith [open_high r B (sizeR r B),s₀.rad]
  have raw := h
  rw [←sz] at raw
  have test := (stamp_raw f g.ne s₀.rad u raw).test
  rw [sz] at test
  have z := expanded h test s₀.one c.mp.le c.thick_le m (incoming x y u) hp s₀.rad ku
  have p := permit z s₀.one s₀.rad (plain_high s₀) (mul_nonneg (Real.rpow_pos_of_pos s₀.pn _).le hp)
  rw [eq,←e₀,name_cost]
  exact ⟨u,p.weigh (weighted low hp s₀.pn)⟩
end Paper

end
end CoulombR3.Section3.TwoChords
