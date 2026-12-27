import CoulombR3.Section3.CoordinatesRelative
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


open Sync PinMoment Reduction.Blocks
variable {P Q : GroupSystem n} {T : Twin P Q} {V : Set (Fin n)}
    {L : Layout V} {D : Path (duration P Q) (Op (State n))}
    {i j l : V} {x : R3} {u s t r Y ρ C δ : ℝ} {p : LocalTestParams}
    {S : Finset (Sym2 V)}

variable {U : Finset (Sym2 V)} {z : State n} {v : Seg (duration P Q)}

variable {β : ℝ}

structure Near (T : Twin P Q) (p : LocalTestParams) (i j : V) (s C δ β : ℝ) : Prop where
  ne : i ≠ j
  total : (∫ t in common P Q, |t-s| * T.K s(i.val,j.val) t) ≤ C
  tail : (∫ t in common P Q \ window p n (duration P Q) s, |t-s| * T.K s(i.val,j.val) t) ≤ β
  adjacent : (∫ t in window p n (duration P Q) s, neighbors T s(i.val,j.val) t) ≤ δ

variable (a1 : duration P Q ≤ 1) (hr : |r| ≤ 1) (no : s(i,j) ∉ S) (yes : s(i,j) ∈ U)
    (link : L.Link i j s) (fit : L.Fits (duration P Q))
    (reg : (L.matrix T.ha (lastStage T S U r)).det ≠ 0)
    (y : L.Bound T.ha (lastStage T S U r) Y)
    (cb : L.Cost T.ha (lastStage T S U r) (T.feedback V) 0 ρ Y)
    (c : 0 ≤ C) (d : 0 ≤ δ) (b : 0 ≤ ρ) (near : Near T p i j s C δ β)
include a1 hr no yes link fit reg y cb c d b near

omit a1 c d b in
theorem impulse_remainder (hu : L.off (duration P Q) u) (l : V) (hx : ‖x‖ ≤ 1)
    (ht : t ∈ window p n (duration P Q) s) :
    let Z := L.column T.ha (lastStage T S U r) u l x
    ∀ q, q = s ∨ between s t q →
      ‖relative i j (Z q) - ∫ v in s..q, coupled T i j r v (Z v)‖ ≤
        hit i j l s t u + (10*δ+2*ρ)*Y := by
  intro Z q hq
  have hs := link.valid fit
  have iz : IntegrableOn Z (common P Q) := L.green_int_time T.ha _ u (fire l x)
  have eq : Z s i = Z s j := link.anchor_eq fit reg u l x
  have vz : relative i j (Z s) = 0 := sub_eq_zero.mpr (congrArg Prod.snd eq)
  have a : q ∈ uIcc s t := hq.elim (fun e => e.symm ▸ left_mem_uIcc) (fun e => ⟨e.1.le,e.2.le⟩)
  have w := velocity_split T S U r hu i j l x hs (uIcc_subset_Icc hs ht.1 a)
  change relative i j (Z q) - relative i j (Z s) - _ = _ at w
  rw [vz,sub_zero] at w
  rw [w]
  apply (norm_add_le ..).trans
  refine add_le_add (hit_bound near.ne l hx (link.miss hu) hq)
    (other_cost near.ne hr no yes (window_meas ..) inter_subset_left
      ((uIcc_subset_uIcc_left a).trans (within_window hs ht)) y.1 ?_ iz near.adjacent ?_)
  · exact fun v hv k => (norm_fst_le _).trans (y.2 u hu l x hx v hv k)
  simpa only [zero_add] using cb.column u hu l x hx

end
end CoulombR3.Section3.Coordinates
