import NewtonI.Coordinates.Near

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

open Sync PinMoment Reduction.Blocks
variable {P Q : Trial A} {T : Twin P Q} {V : Set (Fin A.n)}
    {L : Layout V} {D : Orbit.Path (P.commonTime Q) (Op (CoulombR3.Section2.Particles.State A.n))}
    {i j l : V} {x : R3} {u s t r Y ρ C δ : ℝ} {p : LocalTestParams}
    {S : Finset (Sym2 V)}

variable {U : Finset (Sym2 V)} {β : ℝ}

lemma integral_linear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Set ℝ} {z : ℝ → E} (L : E →L[ℝ] R3)
    (h : IntegrableOn z J) : IntegrableOn (fun v => L (z v)) J := L.integrable_comp h

lemma projected_position {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X W : E →L[ℝ] R3} {F : ℝ → E →L[ℝ] R3} {Z : ℝ → E} {k : ℝ → ℝ}
    {s t C R : ℝ} (hs : s ∈ Icc 0 a)
    (ht : t ∈ Icc 0 a) (iz : IntegrableOn Z (Icc 0 a)) (z : X (Z s) = 0)
    (fac : Continuous F)
    (move : ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 a, X (Z v) - X (Z u) = ∫ r in u..v, W (Z r))
    (pr : 0 ≤ R)
    (ctrl : ∀ v ∈ Icc 0 a, ‖F v (Z v)‖ ≤ 2*k v * ‖X (Z v)‖)
    (rest : ∀ v, v = s ∨ between s t v →
      ‖W (Z v) - ∫ w in s..v, F w (Z w)‖ ≤ R)
    (total : TwoLoads k a s C) :
    ‖X (Z t)‖ ≤ C * R * |t-s| := by
  exact two_position (X:=fun v => X (Z v)) (W:=fun v => W (Z v)) (F:=fun v => F v (Z v))
    hs ht total pr (integral_linear W iz) (on_apply fac.continuousOn iz) move z ctrl rest

lemma sep_eq (i j : Fin n) (z : State n) (e : z i = z j) : sep i j z = 0 :=
  sub_eq_zero.mpr (congrArg Prod.fst e)

set_option maxHeartbeats 330000 in
lemma concentrated {Z : ℝ → CoulombR3.Section2.Particles.State A.n} {β R : ℝ} (near : Near T p i j s C β) (hr : |r| ≤ 1) (hs : s ∈ P.commonSet Q)
    (ht : t ∈ P.commonSet Q) (iz : IntegrableOn Z (P.commonSet Q))
    (eq : Z s i = Z s j)
    (move : ∀ u ∈ P.commonSet Q, ∀ v ∈ P.commonSet Q, sep i j (Z v) - sep i j (Z u) =
      ∫ r in u..v, relative i j (Z r))
    (pr : 0 ≤ R)
    (rest : ∀ v, v = s ∨ between s t v →
      ‖relative i j (Z v) - ∫ w in s..v, coupled T i j r w (Z w)‖ ≤ R) :
    ‖sep i j (Z t)‖ ≤ C * R * |t-s| := by
  have zero := NewtonI.Coordinates.sep_eq (n:=A.n) i.val j.val (Z s) eq
  have ctr (v) (hv : v ∈ P.commonSet Q) := coupled_bound T near.ne hr hv (Z v)
  refine projected_position (a:=P.commonTime Q) (s:=s) (t:=t) (C:=C) (R:=R)
    (E:=CoulombR3.Section2.Particles.State A.n) (Z:=Z) (X:=sep i j) (W:=relative i j)
    (F:=coupled T i j r) (k:=T.K s(i.val,j.val)) hs ht iz zero
    (coupled_cont T i j r) move pr ctr rest near.two

variable (link : Pinned L T p S U i j s r δ ρ Y) (near : Near T p i j s C β)
include link near
theorem freeresp (hr : |r| ≤ 1) (y : L.Bound T.ha (lastStage T S U r) Y)
    (d : 0 ≤ δ) (b : 0 ≤ ρ) (hu : L.off (P.commonTime Q) u) (l : V) (hx : ‖x‖ ≤ 1)
    (ht : t ∈ window p A.n (P.commonTime Q) s) :
    ‖sep i j (L.column T.ha (lastStage T S U r) u l x t)‖ ≤
      C * (hit i j l s t u + (10*δ+2*ρ)*Y) * |t-s| := by

  have hy : 0 ≤ hit i j l s t u + (10*δ+2*ρ)*Y :=
    add_nonneg (hit_nn ..) (mul_nonneg (by positivity) y.1)
  refine concentrated near hr link.valid ht.1
    (Z:=L.column T.ha (lastStage T S U r) u l x) (L.green_int_time T.ha _ u (fire l x))
    (link.anchor_eq u l x) ?_ hy (impulse_remainder link near hu l hx ht)
  exact fun _ a _ h => relative_position (T:=T) (last_dynamic T S U r) hu i j l x a h
end
end NewtonI.Coordinates



