import NewtonI.Coordinates.Wiring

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

open SimpleGraph Sync Reduction.Blocks PinMoment
variable {T : Twin P Q} {Y X δ σ ρ r : ℝ} {H : Full A.n}
  {D : Orbit.Path (P.commonTime Q) (Op (CoulombR3.Section2.Particles.State A.n))}
  {L : Layout H.verts} {F R : SimpleGraph H.verts} {d : H.verts → ℕ}
  {e : Sym2 H.verts} {E J Z S₀ : Finset (Sym2 H.verts)}
open Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Forest
variable {bg : Background} {p : PinLedger.Plan H} {u : PairId A.n → ℝ}
  {a b c B α ε m : ℝ} {k : Trial.Ranks}
open Replay
open CoulombR3.Section3.Coordinates.Tree
attribute [local instance high] Replay.liveEq
variable {l : List (Move H.verts)} {i j : ℕ} {t₀ : H.verts → ℝ}
open Exterior
abbrev eligible (P : Trial A) (k : Trial.Ranks) (H : Full A.n) (c B α ε : ℝ) :=
  Exterior.Selected k.K k.g k.r k.δ α ε k.ζ c B P.N (P.marked k.ν) H P.eventW P.partW

lemma card_limit (h : eligible P k H c B α ε) (hc : 0 < c) :
    ((edges H.coe).card:ℝ) ≤ 100*c*Real.log P.N := by
  obtain ⟨_,J,rfl,_,_,z,_⟩ := h
  have e := (div_le_iff₀ (mul_pos hc (Real.log_pos P.G.N_one))).mp (max_le_iff.mp z).1
  rw [edge_count,mul_assoc]
  exact e

lemma pin_qsmall (a : p.Valid bg P) (m : e ∈ p.M.edgeSet) :
    P.pinQ (embedEdge H e) ≤ P.N ^ (-(1/3:ℝ)+pinLevels bg (p.i+1)) := by
  rw [a.2.2.1] at m
  induction e using Sym2.inductionOn with
  | _ x y => exact m.2.2

lemma pair_limit (a : p.Valid bg P) (h : eligible P k H c B α ε)
    (hk : k.g = (Gcut bg)) (hv : nu bg ≤ k.ν) :
    (edges p.M).card ≤ (Gcut bg) := by
  obtain ⟨_,J,eq,_,rk,_⟩ := h
  have low : pinLevels bg (p.i+1) ≤ k.ν :=
    ((pinLevels_strictAnti bg).antitone (Nat.zero_le _)).trans ((nuPin_le_nu bg).trans hv)
  have s : ((edges p.M).image (embedEdge H) : Set (Sym2 (Fin A.n))) ⊆
      (H.edgeSet ∩ (P.marked k.ν : Set (Sym2 (Fin A.n)))) := by
    intro i m
    obtain ⟨j,b,rfl⟩ := Finset.mem_image.mp m
    have inc : p.M ≤ H.coe := a.2.2.2.2.2.2.1.trans (deleteEdges_le _)
    have t := embed_mem_edgeSet (edgeSet_mono inc (edges_iff.mp b))
    exact ⟨t,paired_edge_marked P P.one low (H.edgeSet_subset t) (pin_qsmall a (edges_iff.mp b))⟩
  have t := Pins.distinguished_small J rk
  rw [eq] at t
  have z := (Set.ncard_le_ncard s).trans_lt t
  rw [Set.ncard_coe_finset,Finset.card_image_of_injective _ (embed_inj H),hk] at z
  exact z.le

def coordList (bg : Background) {i : ℕ} (hi : i ≤ (Gcut bg)) : CoordPowers (stages bg) :=
  Pins.Powers.list (alpha_pos bg) (nuPin_pos bg) (pinLevels_pos bg ((Gcut bg)+1)) le_rfl i hi

lemma Playback.rails (a : Playback P bg p l) (est : Estimates P Q bg p u)
    (fit : (gaugeAt p l u t₀).Fits (P.commonTime Q))
    (bd : Bands (coordList bg a.valid.1) (pinParam bg p.i) 2 (P.L.chi/5) (limit bg) P.N (gate bg)) :
    Rails (twin P Q) (gaugeAt p l u t₀) bg p u (coordList bg a.valid.1) (limit bg) (gate bg) := by
  have y := a.basis (u:=u) (t₀:=t₀)
  obtain ⟨_,_,_,_,_,_,_,ac,_,_,_,sub,_⟩ := a.valid
  exact ⟨fun _ => rfl,fun _ => rfl,bd,est,ac,sub,weld (p:=p) y,⟨_,y.rooted⟩,fit⟩

def response (bg : Background) (i : ℕ) (N : ℝ) := N^((pinParam bg i).chi/1000)


/-- Newton's secant estimate costs twice the corresponding single-sign
budget. Apply the prescribed bound at twice the current response. -/
lemma prescribed_room {Y a N δ : ℝ}
    (h : Room (2*Y) (2*(2*Y)) 0 (CoulombR3.Section3.Coordinates.extra a N) δ) :
    Room Y (2*Y) 0 (4*(8*N^(-a/2))) δ := by
  refine ⟨le_rfl,by have := h.nn;unfold CoulombR3.Section3.Coordinates.extra at this;linarith,?_,by ring_nf;exact le_rfl,?_⟩
  · apply le_trans _ h.small
    unfold CoulombR3.Section3.Coordinates.extra
    exact le_of_eq (by ring)
  apply le_trans _ h.loss
  unfold CoulombR3.Section3.Coordinates.extra
  exact le_of_eq (by ring)

lemma finish_playback (a : Playback P bg p l) (b : Playback Q bg p l)
    (v : Rails T L bg p u (coordList bg a.valid.1) (limit bg) (gate bg))
    (old : Ordered T H.verts L (edges p.M ∪ covered l)
      (cap (coordList bg a.valid.1) 0 P.N) (l.length*(gate bg))) :
    Ordered T H.verts L (reinstated p) (response bg p.i P.N) (gate bg + l.length*(gate bg)) := by
  have top := v.bands.top 0 (Nat.zero_le _)
  have y := v.bands.cap_nn 0
  by_cases eq : covered l = p.L.toFinset
  · rw [eq] at old
    exact old.mono ((le_mul_of_one_le_left y (by norm_num : (1:ℝ) ≤ 2)).trans top)
      (le_add_of_nonneg_left (toll_pos _).le)
  have bad : ¬p.L.toFinset ⊆ covered l := fun h => eq (Finset.Subset.antisymm a.sub h)
  obtain ⟨e,m,n⟩ := Finset.not_subset.mp bad
  have hm := List.mem_toFinset.mp m
  have z := a.missing e hm n
  obtain ⟨inc,dis,_⟩ := support a.valid
  have d : Disjoint {e} (edges p.M ∪ covered l) :=
    Finset.disjoint_singleton_left.mpr (fun t => (Finset.mem_union.mp t).elim
      (fun j => Finset.disjoint_left.mp dis j m) n)
  have ro := prescribed_room (v.bands.prescribed _ (by positivity) top)
  have ins : reinstated p = {e} ∪ (edges p.M ∪ covered l) := by
    rw [reinstated,z.1]
    ext; simp
  rw [ins]
  apply Ordered.mono _ top le_rfl
  refine one old v.fit d ro ?_
  intro _ _ _ _ t
  exact Twin.weak t (embedded (inc m))
    ((v.estimates.deleted 0 (by unfold Pins.Powers.count;omega) _).2.2 _
      z.2.2.2 (b.missing e hm n).2.2.2)

theorem reinsert (a : Playback P bg p l) (b : Playback Q bg p l)
    (v : Rails T (gaugeAt p l u t₀) bg p u (coordList bg a.valid.1) (limit bg) (gate bg))
    {C : ℝ} (g : Grid T H (gaugeAt p l u t₀) p.M (Tree.ht p.U p.z)
      u C A.T (2*ε) (pinLevels bg (p.i+1)))
    (count : (edges p.M).card ≤ (Gcut bg))
    (he : 0 ≤ ε) (hε : 2*ε ≤ pinLevels bg ((Gcut bg)+1)) :
    Ordered T H.verts (gaugeAt p l u t₀) (reinstated p) (response bg p.i P.N) (gate bg + l.length*(gate bg)) := by
  let W := coordList bg a.valid.1
  let L := gaugeAt p l u t₀
  have hn := pinLevels_pos bg (p.i+1)
  have yr := g.Gzero count (by positivity) hn.le
  have init : Ordered T H.verts L (edges p.M ∪ ∅) (1 * cap W l.length P.N) 0 := by
    rw [one_mul,Finset.union_empty]
    refine ⟨yr.mono (le_trans ?_ (v.bands.initial l.length)),?_⟩
    · exact Real.rpow_le_rpow_of_exponent_le P.one
        (mul_le_mul_of_nonneg_left (add_le_add hε le_rfl) (by positivity))
    rw [neg_zero,Real.exp_zero]
    exact (T.ref_det g.rooted g.fit).ge
  obtain ⟨sub,dis,sz⟩ := support a.valid
  have d := v.reinsert a.ledger.1 b.ledger.1 (a.short.trans (step_budget a.valid)) a.ledger.2
    (a.sub.trans sub) ((Nat.cast_le.mpr (Finset.card_le_card a.sub)).trans sz)
    (by rw [Finset.union_empty];exact dis.mono_right a.sub)
    le_rfl (by norm_num) init
  rw [Finset.union_empty,one_mul,add_zero] at d
  exact finish_playback a b v d

lemma sum_gate (a : Playback P bg p l) : (gate bg) + (gate bg + l.length*(gate bg)) ≤ Real.log 2 := by
  have len : (l.length:ℝ) ≤ (stages bg) := Nat.cast_le.mpr (a.short.trans (step_budget a.valid))
  have gp : 0 < (gate bg) := toll_pos _
  have h : gate bg + (gate bg + l.length * gate bg) ≤ ((stages bg)+2:ℝ)*(gate bg) := by
    nlinarith only [gp,mul_le_mul_of_nonneg_right len gp.le]
  exact h.trans_eq (by unfold gate toll; rw [mul_div_cancel₀ _ (by positivity)])

end
end NewtonI.Coordinates



