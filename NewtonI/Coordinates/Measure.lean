import NewtonI.Coordinates.Flow
import CoulombR3.Section3.CoordinatesReduction

/-! Local, fixed-clock Jacobian and secant formulas. The common duration
can vary with the pair of inputs. Adapted from CoordinatesReduction. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {x y : State n} {a : ℝ}
open CoulombR3.Section3.Coordinates
variable {V : Set (Fin n)} (L : Layout V) {b : State n} {v w : Phases V}

def unsheared (b : State n) (v : Phases V) : Phases V :=
  fun i => L.row i (evolve (L.anchor i) (fill b v))

def measure (b : State n) (v : Phases V) : Phases V :=
  slide L.shift (unsheared L b v)

lemma negative (hn : 0 < n) (hx : fill b v ∈ domain a) (ha : 0 ≤ a)
    (i : V) (hi : L.clock i < 0) :
    measure L b v i = ((L.row i (fill b v)).1 + L.clock i • (L.row i (fill b v)).2,
      (L.row i (fill b v)).2) := by
  have h : evolve 0 (fill b v) = fill b v :=
    (hx.choose_spec.evolve_eq hn (show (0:ℝ) ∈ Icc 0 a from ⟨le_rfl,ha⟩)).trans hx.choose_spec.initial
  rw [measure,slide_val]
  simp only [Layout.shift,unsheared,Layout.anchor,min_eq_left hi.le,max_eq_right hi.le,h]

lemma sampled (ha : 0 ≤ a) (h : L.Fits a) (b : State n) (hn : 0 < (n:ℝ))
    {x : Phases V} (hx : fill b x ∈ domain a) :
    unsheared L b x = L.sample ha (track a (fill b x)) := by
  funext i
  rw [L.read ha h,track_apply hn hx]
  rfl

section
variable {x y : Phases V}
theorem secant (ha : 0 ≤ a) (h : L.Fits a) (hn : 0 < (n:ℝ))
    (hx : fill b x ∈ domain a) (hy : fill b y ∈ domain a) :
    measure L b x - measure L b y =
      slide L.shift (L.matrix ha (coeff a hn hx hy) (x-y)) := by
  rw [measure,measure,← map_sub,sampled L ha h b hn hx,sampled L ha h b hn hy,← map_sub,
    track_sub ha hn hx hy]
  have u : fill b x - fill b y = put V (x-y) := by
    rw [fill,fill,add_sub_add_left_eq_sub,map_sub]
  rw [u]
  rfl

theorem jacobian (ha : 0 ≤ a) (h : L.Fits a) (hn : 0 < (n:ℝ)) (hx : fill b x ∈ domain a) :
    ContDiffAt ℝ ∞ (measure L b) x ∧
    HasFDerivAt (measure L b) ((slide L.shift).comp (L.matrix ha (coeff a hn hx hx))) x ∧
    (fderiv ℝ (measure L b) x).det = (L.matrix ha (coeff a hn hx hx)).det := by
  have eq : measure L b =ᶠ[𝓝 x]
      slide L.shift ∘ L.sample ha ∘ track a ∘ fill (V:=V) b := by
    filter_upwards [(fill_deriv b x).continuousAt ((open_domain (by exact_mod_cast hn) ha).mem_nhds hx)] with y hy
    exact congrArg (slide L.shift) (sampled L ha h b hn hy)
  obtain ⟨c,d⟩ := smooth_track ha hn hx
  have sd := (slide L.shift).hasFDerivAt.comp x ((L.sample ha).hasFDerivAt.comp x
    (d.comp x (fill_deriv b x)))
  have md := sd.congr_of_eventuallyEq eq
  have ct : ContDiffAt ℝ ∞ (track a ∘ fill b) x := c.comp x (fill_smooth b).contDiffAt
  have st := (L.sample ha).contDiff.contDiffAt.comp x ct
  refine ⟨((slide L.shift).contDiff.contDiffAt.comp x st).congr_of_eventuallyEq eq,md,?_⟩
  rw [md.fderiv,det_comp,slide_det,one_mul]
  rfl


end

theorem linear_reduction {D : Set (Phases V)} (hn : 0 < (n:ℝ))
    (bound : ∀ x ∈ D, ∀ y ∈ D, ∃ a : ℝ, ∃ ha : 0 ≤ a,
      ∃ hx : fill b x ∈ domain a, ∃ hy : fill b y ∈ domain a,
      L.Fits a ∧ 1/2 ≤ |(L.matrix ha (coeff a hn hx hy)).det|) :
    InjOn (measure L b) D ∧
      ∀ x ∈ D, ContDiffAt ℝ ∞ (measure L b) x ∧ 1/2 ≤ |(fderiv ℝ (measure L b) x).det| := by
  constructor
  · intro x hx y hy eq
    obtain ⟨a,ha,xx,yy,h,e⟩ := bound x hx y hy
    have k := det_inj _ (abs_pos.mp ((by norm_num : (0:ℝ) < 1/2).trans_le e))
    have q := secant L ha h hn xx yy
    rw [eq,sub_self] at q
    apply sub_eq_zero.mp
    apply k
    apply slide_inj L.shift
    rw [← q,map_zero,map_zero]
  · intro x hx
    obtain ⟨a,ha,xx,yy,h,e⟩ := bound x hx x hx
    obtain ⟨c,_,u⟩ := jacobian L ha h hn xx
    exact ⟨c,by rwa [u]⟩

end
end NewtonI.Coordinates
