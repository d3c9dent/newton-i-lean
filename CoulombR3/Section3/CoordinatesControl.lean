import CoulombR3.Section3.CoordinatesExterior
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open Sync Exterior PinMoment
variable {P Q : GroupSystem n} {T : Twin P Q} {R : Rules (Fin n)}
    {D : Path (duration P Q) (Op (State n))} {L : Layout R.H.verts}
    {i : R.H.verts} {j : Fin n} {x : R3} {u t r Y α σ : ℝ} 

def unitFlow (R : Rules (Fin n)) (T : Twin P Q) :=
  response R T.kE (fun _ _ => 1)

structure Control (R : Rules (Fin n)) (T : Twin P Q) (ρ : ℝ) : Prop where
  short : duration P Q ≤ 1
  meas : ∀ i, Measurable (unitFlow R T i)
  eq : equation R T.kE (duration P Q) (unitFlow R T)
  finite : ∀ i t, t ∈ common P Q → unitFlow R T i t ≠ ⊤
  paid : returned R T.kE (unitFlow R T) (duration P Q) ≤ ENNReal.ofReal ρ
  nonneg : 0 ≤ ρ

theorem control (h : Outside R T.kE (duration P Q) n α σ) (s : duration P Q ≤ 1) :
    Control R T ((n:ℝ)^(-min α σ/2)) := by
  obtain ⟨m,_,eq,b,paid,_⟩ := h.1 (fun _ _ => 1) (fun _ _ => measurable_const) (fun _ _ _ _ => le_rfl)
  exact ⟨s,m,eq,fun i t ht => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b i t ht),paid,by positivity⟩

variable {ρ : ℝ} (c : Control R T ρ) (h : ExternalRows T R.H.verts D)
    (y : L.Bound T.ha D Y) (hu : L.off (duration P Q) u) (i : R.H.verts) (hx : ‖x‖ ≤ 1)
include c h y hu hx

lemma Control.norm_alt (e : Y < r) (j : Fin n) (ht : t ∈ common P Q) :
    ‖pos j (L.column T.ha D u i x t)‖ ≤ r * (unitFlow R T j t).toReal := by
  have pr := y.1.trans_lt e
  obtain ⟨m,b,p⟩ := T.limited
  have eq := matrix_scale (h.matrix (R:=R) hu i x) r⁻¹
  have co := matrix_comparison (branch_dom T) eq
    (fun j hj => (continuousOn_const (c:=r⁻¹)).smul (exterior_cont T D hu i x j hj)) ?_ c.short b p c.eq j t ht
  · rw [← ofReal_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pr)] at co
    have co := co.trans_eq (ENNReal.ofReal_toReal (c.finite j t ht)).symm
    exact (inv_mul_le_iff₀ pr).mp ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp co)
  intro j hj v hv
  rw [← ofReal_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pr),
    ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_mul_le_iff₀ pr,mul_one]
  exact (norm_fst_le _).trans ((y.2 u hu i x hx v hv ⟨j,hj⟩).trans e.le)

theorem Control.norm (j : Fin n) (ht : t ∈ common P Q) :
    ‖pos j (L.column T.ha D u i x t)‖ ≤ Y * (unitFlow R T j t).toReal := by
  apply ge_of_tendsto (f:=fun r => r * (unitFlow R T j t).toReal) (x:=𝓝[>] Y)
    (tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.mul continuousAt_const))
  filter_upwards [self_mem_nhdsWithin] with r e
  exact c.norm_alt h y hu i hx e j ht

end
end CoulombR3.Section3.Coordinates
