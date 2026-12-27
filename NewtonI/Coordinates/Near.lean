import NewtonI.Coordinates.Two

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
    {L : Layout V} {D : Orbit.Path (P.commonTime Q) (Op (State A.n))}
    {i j l : V} {x : R3} {u s t r Y ρ C δ : ℝ} {p : LocalTestParams}
    {S : Finset (Sym2 V)}

variable {U : Finset (Sym2 V)} {β : ℝ}

structure Near (T : Twin P Q) (p : LocalTestParams) (i j : V) (s C β : ℝ) : Prop where
  ne : i ≠ j
  total : (∫ t in P.commonSet Q, |t-s| * T.K s(i.val,j.val) t) ≤ C
  tail : (∫ t in P.commonSet Q \ window p A.n (P.commonTime Q) s, |t-s| * T.K s(i.val,j.val) t) ≤ β
  two : TwoLoads (T.K s(i.val,j.val)) (P.commonTime Q) s C

/-- A relative measurement and two simultaneous absolute measurements give
the same zero relative phase, with different estimates for the other rows. -/
structure Pinned (L : Layout V) (T : Twin P Q) (p : LocalTestParams)
    (S U : Finset (Sym2 V)) (i j : V) (s r δ ρ Y : ℝ) : Prop where
  valid : s ∈ P.commonSet Q
  miss : ∀ u, L.off (P.commonTime Q) u → u ≠ s
  anchor_eq : ∀ u l x, L.column T.ha (lastStage T S U r) u l x s i =
    L.column T.ha (lastStage T S U r) u l x s j
  cheap : ∀ u, L.off (P.commonTime Q) u → ∀ l x, ‖x‖ ≤ 1 →
    ∀ q, uIcc s q ⊆ window p A.n (P.commonTime Q) s →
      ‖∫ v in s..q, other T S U i j r v (L.column T.ha (lastStage T S U r) u l x v)‖ ≤
        (10*δ+2*ρ)*Y

theorem pin_link (hr : |r| ≤ 1) (no : s(i,j) ∉ S) (yes : s(i,j) ∈ U)
    (li : L.Link i j s) (fit : L.Fits (P.commonTime Q))
    (reg : (L.matrix T.ha (lastStage T S U r)).det ≠ 0)
    (y : L.Bound T.ha (lastStage T S U r) Y)
    (cb : L.Cost T.ha (lastStage T S U r) (T.feedback V) 0 ρ Y)
    (ne : i ≠ j)
    (adj : (∫ t in window p A.n (P.commonTime Q) s, neighbors T s(i.val,j.val) t) ≤ δ) :
    Pinned L T p S U i j s r δ ρ Y := by
  refine ⟨li.valid fit,fun _ hu => Layout.Link.miss li hu,li.anchor_eq fit reg,?_⟩
  intro u hu l x hx q hq
  refine other_cost ne hr no yes (window_meas ..) inter_subset_left hq y.1 ?_
    (L.green_int_time T.ha _ u (fire l x)) adj ?_
  · exact fun v hv k => (norm_fst_le _).trans (y.2 u hu l x hx v hv k)
  simpa only [zero_add] using cb.column u hu l x hx

lemma Pinned.moment (link : Pinned L T p S U i j s r δ ρ Y)
    (y : L.Bound T.ha (lastStage T S U r) Y) :
    L.Lever T.ha (lastStage T S U r) i j Y (fun t => |t-s|) := by
  intro u hu l x hx t ht
  let z := L.column T.ha (lastStage T S U r) u l x
  have e : pos i (z s) = pos j (z s) := congrArg Prod.fst (link.anchor_eq u l x)
  change ‖pos i (z t) - pos j (z t)‖ ≤ _
  rw [show pos i (z t) - pos j (z t) =
      (pos i (z t) - pos i (z s)) - (pos j (z t) - pos j (z s)) by rw [e,sub_sub_sub_cancel_right],
    mul_assoc,two_mul]
  have d := last_dynamic T S U r
  exact (norm_sub_le _ _).trans (add_le_add (y.travel d hu hx l i link.valid ht)
    (y.travel d hu hx l j link.valid ht))

variable (link : Pinned L T p S U i j s r δ ρ Y) (near : Near T p i j s C β)
include link near
theorem impulse_remainder (hu : L.off (P.commonTime Q) u) (l : V) (hx : ‖x‖ ≤ 1)
    (ht : t ∈ window p A.n (P.commonTime Q) s) :
    let Z := L.column T.ha (lastStage T S U r) u l x
    ∀ q, q = s ∨ between s t q →
      ‖relative i j (Z q) - ∫ v in s..q, coupled T i j r v (Z v)‖ ≤
        hit i j l s t u + (10*δ+2*ρ)*Y := by
  intro Z q hq
  have hs := link.valid
  have iz : IntegrableOn Z (P.commonSet Q) := L.green_int_time T.ha _ u (fire l x)
  have eq : Z s i = Z s j := link.anchor_eq u l x
  have vz : relative i j (Z s) = 0 := sub_eq_zero.mpr (congrArg Prod.snd eq)
  have a : q ∈ uIcc s t := hq.elim (fun e => e.symm ▸ left_mem_uIcc) (fun e => ⟨e.1.le,e.2.le⟩)
  have w := velocity_split T S U r hu i j l x hs (uIcc_subset_Icc hs ht.1 a)
  change relative i j (Z q) - relative i j (Z s) - _ = _ at w
  rw [vz,sub_zero] at w
  rw [w]
  apply (norm_add_le ..).trans
  refine add_le_add (hit_bound near.ne l hx (link.miss _ hu) hq)
    (link.cheap u hu l x hx q ((uIcc_subset_uIcc_left a).trans (within_window hs ht)))

end
end NewtonI.Coordinates
