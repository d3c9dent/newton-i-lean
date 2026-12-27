import NewtonI.Coordinates.Faces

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

lemma triple_product {d : ℝ} (g : P.smallTrees 3 d)
    {a b c e : Fin A.n} (ab : a ≠ b) (bc : b ≠ c) (ce : c ≠ e)
    (ac : a ≠ c) (ae : a ≠ e) (be : b ≠ e) :
    P.eventW s(a,b) * P.eventW s(b,c) * P.eventW s(c,e) ≤ P.N^(1+d) := by
  let w : (⊤ : SimpleGraph (Fin A.n)).Walk a e :=
    .cons ab (.cons bc (.cons ce .nil))
  have hp : w.IsPath := by
    rw [Walk.isPath_def]
    simp [w,ab,ac,ae,bc,be,ce]
  obtain ⟨t,sz⟩ := Sync.path_tree w hp
  have bound := g _ w.toSubgraph_connected t.isAcyclic (by rw [sz]; simp [w])
  have eq : (Set.toFinite w.toSubgraph.edgeSet).toFinset = w.edges.toFinset := by
    ext
    simp [Walk.edgeSet_toSubgraph,Walk.edgeSet]
  rw [eq] at bound
  have t1 : s(a,b) ≠ s(b,c) := by simp [Sym2.eq_iff,ab,ac]
  have t2 : s(a,b) ≠ s(c,e) := by simp [Sym2.eq_iff,ac,ae]
  have t3 : s(b,c) ≠ s(c,e) := by simp [Sym2.eq_iff,bc,be]
  simpa [w,t1,t2,t3,mul_assoc] using bound

lemma deep_hole (hd : P.DeepSet H)
    (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n) (a : PrefixOK P ch C₀)
    {i j : Fin A.n} (hi : i ∈ H.verts) (hj : j ∈ H.verts) (n : i ≠ j) (no : s(i,j) ∉ H.edgeSet) :
    P.eventW s(i,j) ≤ P.N^(-(3:ℝ)/4) := by
  obtain ⟨x,ix⟩ := hd.covers i hi
  obtain ⟨y,jy⟩ := hd.covers j hj
  have xj : x ≠ j := by rintro rfl; exact no ix
  have iy : i ≠ y := by rintro rfl; exact no jy.symm
  have xy : x ≠ y := by
    rintro rfl
    exact n (hd.matching x ix.snd_mem _ _ ix.symm jy.symm)
  have tr := (a.word a s m).tl
  have u := eventW_ge_deep P s.base m a.choice a.stop tr hd ix.symm
  have v := eventW_ge_deep P s.base m a.choice a.stop tr hd jy
  have le : 3 ≤ k1 bg err := le_trans (by decide : 3 ≤ Physical.kLim) (k1_ge_lim bg err)
  have tree := smallTrees_of_le P le (s.base.graphs rfl P a.rankOK).1
  have q := triple_product tree ix.ne.symm n jy.ne xj xy iy
  have hp := P.nn
  have zz := mul_le_mul u v (by positivity) (P.event_pos _).le
  apply le_of_mul_le_mul_left _ (show 0 < P.N^(1-eps bg err/2)*P.N^(1-eps bg err/2) by positivity)
  apply (mul_le_mul_of_nonneg_right zz (P.event_pos s(i,j)).le).trans
  rw [mul_right_comm _ _ (P.eventW s(i,j))]
  apply q.trans
  rw [← Real.rpow_add hp,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le P.one
    (by linarith only [ch.hTree,eps_small bg h])

lemma deep_hole_mass (hd : P.DeepSet H)
    (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n) (a : PrefixOK P ch C₀) :
    ∑ e ∈ holes H, P.eventW (embedEdge H e) ≤ (holes H).card * P.N^(-(3:ℝ)/4) := by
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro e he
  induction e using Sym2.inductionOn with
  | _ i j =>
    obtain ⟨ne,no⟩ := holes_iff.mp he
    exact deep_hole hd s m a i.property j.property ne no

end
end NewtonI.Coordinates

