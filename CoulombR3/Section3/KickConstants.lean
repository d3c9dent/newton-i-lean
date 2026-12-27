import CoulombR3.Section3.KickToken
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

namespace Kick
variable {e : LocalEdge P} {F : PulseProfile P e.left e.right} {s a N : ℝ} {l : LocalTestParams}

def C₁ (U : Pins.Calibration) (R : ℝ) := 1+6*(R*U.Cq)^2
def c₁ (U : Pins.Calibration) := (16*U.Cq^2)⁻¹
def gain (U : Pins.Calibration) (R : ℝ) := c₁ U/(4*C₁ U R)
def loss (U : Pins.Calibration) (R : ℝ) := (2*C₁ U R/c₁ U)^2
def budget (U : Pins.Calibration) (M R : ℝ) :=
  max 1 (max (divide U M) (max ((2*R*U.Cq+C₁ U R)*U.Cq)
    (max (2*loss U R) (U.Cq/gain U R))))

structure Enough (U : Pins.Calibration) (M R C : ℝ) : Prop where
  rad : 1 ≤ R
  cp : 1 ≤ C
  sep : divide U M ≤ C
  pin : (2*R*U.Cq+C₁ U R)*U.Cq ≤ C
  tai : 2*loss U R ≤ C
  side : U.Cq/gain U R ≤ C

lemma enough {R : ℝ} (h : 1 ≤ R) (p : budget U M R ≤ C) : Enough U M R C := by
  simp only [budget,max_le_iff] at p
  exact ⟨h,p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩

variable {R : ℝ} {p : RoughPin}
structure Ray (N T : ℝ) (U : Pins.Calibration) (R Q : ℝ) (p : RoughPin)
    (K : KeplerSolution) : Prop where
  launch : Launch N T p K
  lo : Q/U.Cq ≤ speed N p
  hi : speed N p ≤ U.Cq*Q
  width : ‖p.2.1‖+‖p.2.2‖ ≤ 2*R*U.Cq*Q
  mass : (∫ t in (0:ℝ)..T, (N*‖K.z t‖^2)⁻¹) ≤ C₁ U R*Q
  right : anchor p + step N ≤ T →
    gain U R*Q ≤ ‖K.v (anchor p + step N)‖ ∧
    (∫ t in (anchor p + step N)..T, (N*‖K.z t‖^2)⁻¹) ≤ loss U R*step N
  left : step N ≤ anchor p →
    gain U R*Q ≤ ‖K.v (anchor p - step N)‖ ∧
    (∫ t in (0:ℝ)..(anchor p - step N), (N*‖K.z t‖^2)⁻¹) ≤ loss U R*step N

theorem Ray.allow {Q T : ℝ} {K : KeplerSolution} (r : Ray N T U R Q p K)
    (h : Enough U M R C) (hn : 1 ≤ N) (hp : 0 < Q) (d : -roughDelta N ≤ p.1) (a : ℝ) :
    p ∈ admitted N a T C := by
  have u := zero_lt_one.trans_le U.hq
  have cp := zero_lt_one.trans_le h.cp
  have rp := zero_lt_one.trans_le h.rad
  have k : 0 < C₁ U R := by unfold C₁; positivity
  have m : 0 < gain U R := by unfold gain c₁; positivity
  have q := (div_le_iff₀ u).mp r.lo
  have v := (div_pos hp u).trans_le r.lo
  refine ⟨r.launch.fit,⟨d,(le_max_left ..).trans r.launch.fit.2.1⟩,?_,?_⟩
  · calc
      _ ≤ 2*R*U.Cq*Q+C₁ U R*Q := add_le_add r.width ((r.launch.total a).trans r.mass)
      _ = (2*R*U.Cq+C₁ U R)*Q := by ring
      _ ≤ (2*R*U.Cq+C₁ U R)*(speed N p*U.Cq) := by gcongr
      _ = (2*R*U.Cq+C₁ U R)*U.Cq*speed N p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h.pin v.le
  intro i
  have hn' : 0 < N := by linarith
  have b : 0 < step N := Real.rpow_pos_of_pos hn' _
  have l := (step_le hn).trans i.1
  have y : p.1+step N ≤ T := by linarith [i.2,step_le hn]
  have g := b.le.trans l
  have z : anchor p = p.1 := max_eq_left g
  have e := r.left (by rw [z]; exact l)
  have f := r.right (by rw [z]; exact y)
  rw [z] at e f
  have w : speed N p / C ≤ gain U R*Q := by
    apply (div_le_iff₀ cp).mpr
    exact r.hi.trans ((mul_le_mul_of_nonneg_right ((div_le_iff₀ m).mp h.side) hp.le).trans_eq
      (by ring))
  refine ⟨(r.launch.tails a b l y).trans ((add_le_add e.2 f.2).trans ?_),?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right h.tai b.le]
  · rw [r.launch.side g ⟨by linarith,y⟩]
    exact w.trans f.1
  rw [r.launch.side g ⟨by linarith,by linarith⟩,←sub_eq_add_neg]
  exact w.trans e.1

end Kick

end
end CoulombR3.Section3.TreeVolume
