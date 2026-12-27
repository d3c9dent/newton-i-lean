import NewtonI.Coordinates.Three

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

open SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
variable {bg : Background} {err C₀ : ℝ} {h : 0 < err} {ch : FixedChoice bg err h}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
variable {d : ℝ}

lemma vertices_of_pairs (hd : P.DeepSet H) :
    Fintype.card H.verts ≤ 2 * (edges H.coe).card := by
  let g := fun e : Sym2 H.verts => ({(ends e).1,(ends e).2} : Finset H.verts)
  have sub : Finset.univ ⊆ (edges H.coe).biUnion g := by
    intro i _
    obtain ⟨j,a⟩ := hd.covers i i.property
    let k : H.verts := ⟨j,a.snd_mem⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨s(i,k),edges_iff.mpr a,?_⟩
    rcases Sym2.eq_iff.mp (ends_eq s(i,k)) with y|y <;> simp [g,y]
  rw [← Finset.card_univ]
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ e ∈ edges H.coe, (g e).card
      ≤ ∑ _e ∈ edges H.coe, 2 := Finset.sum_le_sum fun _ _ =>
        (Finset.card_insert_le ..).trans (by simp)
    _ = _ := by simp [mul_comm]

lemma holes_card (hd : P.DeepSet H) : (holes H).card ≤ (2*(edges H.coe).card)^2 := by
  have s : holes H ⊆ (Finset.univ : Finset (H.verts × H.verts)).image (fun z => s(z.1,z.2)) := by
    intro e _
    induction e using Sym2.inductionOn with
    | _ i j => exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
  refine (Finset.card_le_card s).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ,Fintype.card_prod,← pow_two]
  exact Nat.pow_le_pow_left (vertices_of_pairs hd) _

def SparseWindow (bg : Background) (d χ N : ℝ) :=
  FeeWindow bg d χ N ∧ (2*(d * Real.log N))^2 * N^(-(3:ℝ)/4) ≤ N^(-χ/10)

lemma sparse_window (bg : Background) (hd : 0 ≤ d) :
    ∀ᶠ n : ℕ in atTop, SparseWindow bg d (pinParam bg 0).chi n := by
  apply tendsto_natCast_atTop_atTop.eventually
  have chi := (pinParam bg 0).chi_le_ten_neg4
  norm_num at chi
  filter_upwards [fee_window bg hd (chi_pos bg 0),
    log_budget (show -(3:ℝ)/4 < -(pinParam bg 0).chi/10 by linarith) (sq_nonneg (2*d)) 2]
    with N a b
  exact ⟨a,by rw [← mul_assoc, mul_pow]; exact b⟩

lemma deep_sparse (hd : P.DeepSet H) (hd' : Q.DeepSet H)
    (a : PrefixOK P ch C₀) (b : PrefixOK Q ch C₀)
    (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (w : SparseWindow bg d (pinParam bg 0).chi P.N)
    (size : ((edges H.coe).card:ℝ) ≤ d * Real.log P.N) :
    4 * (∑ e ∈ holes H, edgeMass (twin P Q) H e) ≤
      64 * Real.log P.N * P.N^(-(pinParam bg 0).chi/10) := by
  have n := P.nn
  have l := Real.log_pos P.G.N_one
  have sz : ((holes H).card:ℝ) ≤ (2*(d * Real.log P.N))^2 := by
    have g := Nat.cast_le (α:=ℝ) |>.mpr (holes_card hd)
    push_cast at g
    exact g.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left size (by norm_num)) _)
  have q := (mul_le_mul_of_nonneg_right sz (Real.rpow_nonneg n.le (-(3:ℝ)/4))).trans w.2
  have q1 := (deep_hole_mass hd s m a).trans q
  have q2 := (deep_hole_mass hd' s m b).trans q
  have e := Finset.sum_le_sum (s:=holes H) fun e _ => edgeMass_bound (twin P Q) H e
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at e
  have p := e.trans (mul_le_mul_of_nonneg_left (add_le_add q1 q2) (by positivity))
  linarith only [p,show 0 ≤ Real.log P.N * P.N^(-(pinParam bg 0).chi/10) by positivity]

end
end NewtonI.Coordinates

