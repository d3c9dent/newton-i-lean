import NewtonI.Coordinates.Exterior
import NewtonI.Outside.Return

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
variable {n : ℕ} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

open Exterior Layout
variable {H : Full A.n} {T : Twin P Q}
    {D : Orbit.Path (P.commonTime Q) (Op (State A.n))} {L : Layout H.verts}
    {i : H.verts} {j : Fin A.n} {x : R3} {u t r Y ρ : ℝ}

def influx (P Q : Trial A) (H : Full A.n) (X : Fin A.n → ℝ → ℝ) (t : ℝ) :=
  ∑ i : H.verts, ∑ j ∈ Twin.outside H.verts, P.bare Q s(i.val,j) t * X j t

structure Control (H : Full A.n) (T : Twin P Q) (ρ : ℝ) where
  X : Fin A.n → ℝ → ℝ
  ext : ∀ U : P.Exterior Q H, ∀ j t, t ∈ P.commonSet Q → ‖U.z j t‖ ≤ X j t
  int : IntegrableOn (influx P Q H X) (P.commonSet Q)
  paid : (∫ t in P.commonSet Q, influx P Q H X t) ≤ ρ

lemma control_of_outside {X : Fin A.n → ℝ → ℝ}
    (meas : ∀ i, Measurable (X i)) (nn : ∀ i t, 0 ≤ X i t)
    (bd : ∀ i t, t ∈ P.commonSet Q → X i t ≤ P.N^(2:ℝ))
    (ret : (∫ t in P.commonSet Q,
        ∑ i ∈ H.verts.toFinset, ∑ j : Fin A.n, if j ∈ H.verts then 0 else
          P.kernel Q (P.label s(i,j)) (Q.label s(i,j)) t * X j t) ≤ ρ)
    (sol : ∀ zin : Fin A.n → ℝ → R3,
      (∀ i ∈ H.verts, Measurable (zin i)) →
      (∀ i ∈ H.verts, ∀ t ∈ P.commonSet Q, ‖zin i t‖ ≤ 1) →
      ∃ U : P.Exterior Q H,
        (∀ i ∈ H.verts, U.z i = zin i) ∧
        (∀ V : P.Exterior Q H, (∀ i ∈ H.verts, V.z i = zin i) →
          ∀ i t, t ∈ P.commonSet Q → U.z i t = V.z i t) ∧
        ∀ i t, t ∈ P.commonSet Q → ‖U.z i t‖ ≤ X i t) :
    Nonempty (Control H T ρ) := by
  refine ⟨⟨X,?_,?_,?_⟩⟩
  · intro U j t ht
    obtain ⟨W,_,uniq,paid⟩ := sol U.z U.meas U.inside
    rw [← uniq U (fun _ _ => rfl) j t ht]
    exact paid j t ht
  · unfold influx
    refine integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ?_))
    have h := (P.bare_cont Q s(i.val,j)).integrableOn_Icc (μ:=volume)
    apply h.mul_bdd (c:=P.N^(2:ℝ)) (meas j).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa [Real.norm_eq_abs,abs_of_nonneg (nn j t)] using bd j t ht
  · refine le_trans (le_of_eq ?_) ret
    apply setIntegral_congr_fun measurableSet_Icc
    intro t _
    unfold influx Twin.outside
    rw [← Finset.sum_subtype H.verts.toFinset (p:=fun i => i ∈ H.verts) (fun i => by simp)
      (fun i => ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.verts), P.bare Q s(i,j) t * X j t)]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun j _ => by by_cases h : j ∈ H.verts <;> simp [h,Trial.bare])

namespace Control
variable (c : Control H T ρ) (h : ExternalRows T H.verts D)
    (y : L.Bound T.ha D Y) (hu : L.off (P.commonTime Q) u) (i : H.verts) (hx : ‖x‖ ≤ 1)
include h y hu hx

lemma norm_alt (e : Y < r) (j : Fin A.n) (ht : t ∈ P.commonSet Q) :
    ‖pos j (L.column T.ha D u i x t)‖ ≤ r * c.X j t := by
  have pr := y.1.trans_lt e
  let z := L.column T.ha D u i x
  let U : P.Exterior Q H := {
    z := fun j v => r⁻¹ • pos j (z v)
    v := fun j v => r⁻¹ • vel j (z v)
    inside := by
      intro k hk v hv
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pr), inv_mul_le_iff₀ pr,mul_one]
      exact (norm_fst_le _).trans ((y.2 u hu i x hx v hv ⟨k,hk⟩).trans e.le)
    meas := fun k _ => (measurable_const (a:=r⁻¹)).smul (position_meas T D L i x k u)
    motion := fun _ hk => external_rescale h hu i x hk _ }
  have b := c.ext U j t ht
  change ‖r⁻¹ • pos j (z t)‖ ≤ _ at b
  rwa [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pr),inv_mul_le_iff₀ pr] at b

lemma norm (j : Fin A.n) (ht : t ∈ P.commonSet Q) :
    ‖pos j (L.column T.ha D u i x t)‖ ≤ Y * c.X j t := by
  apply ge_of_tendsto (f:=fun r => r * c.X j t) (x:=𝓝[>] Y)
    (tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.mul continuousAt_const))
  filter_upwards [self_mem_nhdsWithin] with r e
  exact c.norm_alt h y hu i hx e j ht

end Control
end
end NewtonI.Coordinates
