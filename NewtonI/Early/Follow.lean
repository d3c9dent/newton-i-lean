import NewtonI.Early.Track
import NewtonI.Early.Budget

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Early
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Binary Physical Passage
variable {A : Cover.Family} {R : Trial A} {bg : Background} {e : Edge A.n} {t s τ ε : ℝ}
  {n : ℕ} {D : Setup} {x y : Two} {I : NewtonBackground} {err : ℝ} {h : 0 < err}
open Descent

/-- A globally defined, measure-preserving comparison on each speed class.
The cutoff radius is half the lower endpoint of the pericentre class. -/
def model (D : Setup) (p : ℝ) : Setup :=
  {D with R := if 0 < p then p/2/D.S else 1
          hr := by have := D.hs; split <;> positivity}

lemma model_cut (D : Setup) (hp : 0 < p) : (model D p).S * (model D p).R ≤ p/2 := by
  simp [model,hp,mul_div_cancel₀ _ D.hs.ne']

def seed (R : Trial A) (e : Edge A.n) := select e.l e.r R.P.x

lemma follow (s : R.Stopped) (hd : R.deep e) (hm : Matches bg A A.n)
    (c : R.q = qChoice bg err h)
    (pay : Paid bg err A.n) (upper : q ≤ 2*R.N^(-(7:ℝ)/25)) (hq : 0 < q)
    (eq : R.G.θ e = R.N^(df bg err)) (ep : p = distance R.N⁻¹ q (R.G.θ e))
    (hp : p ≤ R.G.p e) :
    let D := model A.D p
    ∀ u ∈ Icc 0 (R.G.τ e),
      ‖shift (R.P.two e.l e.r u) (D.trace (seed R e) u)‖ ≤ p/8 ∧
        D.R ≤ ‖D.y (seed R e) u‖ := by
  let D := model A.D p
  have hp₀ : 0 < p := ep.symm ▸ (distance_pos (inv_pos.mpr R.nn) hq (zero_lt_one.trans_le hd.2))
  have m := R.P.members (R.high_errors s hd)
  have t : Tube.Members D A.n (R.P.two e.l e.r) (R.P.errors e.l e.r) 0 R.P.s R.ε :=
    ⟨m.start,m.finish,m.reset,m.prim,m.bound,m.dx,m.dv⟩
  apply compare (R.arc s hd.1) D _ _ t _ A.scale (by intro u; rfl) hp
    (model_cut _ hp₀) R.eps.le
  · rw [R.arc_theta,ep,eq,show D.B.L0 = bg.L0 from hm.2.2.2.2.2.2]
    have e0 : R.ε = R.N^(-(1/2:ℝ)+lamStar bg) := by rw [Trial.ε,c]; rfl
    rw [e0]
    exact pay _ hq upper
  change select e.l e.r (R.P.z 0) = _
  rw [R.P.regular.initial]
  rfl

lemma distance_upper {Q r θ : ℝ} (hm : 0 < m) (hr : 0 < r) (hu : 0 < Q)
    (hd : 0 < θ) (eq : θ = m*r⁻¹/Q^2)
    (lo : q/2 ≤ Q) (hq : 0 < q) : r ≤ 4*distance m q θ := by
  have b := pow_le_pow_left₀ (by positivity) lo 2
  rw [distance,← mul_div_assoc,le_div_iff₀ (by positivity),eq]
  have t : 0 < Q^2 := by positivity
  field_simp
  linarith
end
end NewtonI.Early

