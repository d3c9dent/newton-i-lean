import NewtonI.Coordinates.Return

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
def endBound (bg : Background) (i : ℕ) (N : ℝ) := N^((pinParam bg i).chi/500)

lemma backflow_small {i : ℕ} (f : P.PinFacts bg i) :
    backflow P bg ≤ P.N^(-(pinParam bg i).chi/10) := by
  refine Real.rpow_le_rpow_of_exponent_le P.one ?_
  have w : (pinParam bg i).chi/5 ≤ min (alpha bg) (P.L.chi/5) :=
    le_min (by linarith only [chi_alpha bg i,alpha_pos bg]) (div_le_div_of_nonneg_right f.chi (by norm_num))
  linarith

lemma final_slot (a : PrefixOK P ch C₀) (s : Tuned bg ch Mp C₀ A.n)
    {i : ℕ} (f : P.PinFacts bg i) :
    Room (response bg i P.N) (endBound bg i P.N) (flat (loadPrice bg A.b))
      (lastFee (100*ch.c*Real.log P.N) (loadPrice bg A.b)
        (incidentFee (pinParam bg i) P.N) (backflow P bg) (P.N^(-pinLevels bg i))
        (P.N^(-(pinParam bg i).chi/2)) (sparseFee P.N (eps bg err) (alpha bg))) (gate bg) := by
  have hi : i ≤ (Gcut bg)+1 := f.index.trans (Nat.le_succ _)
  have hp := P.nn
  have lp := Real.log_pos P.G.N_one
  have cp := ch.hc
  have hb := A.bp
  have hχ := chi_pos bg i
  have hc : (pinParam bg i).chi = pinLevels bg i / 1000 := rfl
  have he := eps_alpha bg h
  refine s.num.2.1 i hi _ _ _ _ _ _ _ (by positivity) le_rfl
    (by unfold loadPrice; positivity) (s.tight.loaded a.choice hi)
    (by unfold incidentFee; positivity) ?_ (by unfold backflow; positivity)
    (backflow_small f) (by positivity) ?_ (by positivity) ?_
    (by unfold sparseFee; positivity) ?_
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le P.one (by linarith)) (by norm_num)
  · exact Real.rpow_le_rpow_of_exponent_le P.one (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le P.one (by linarith)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [he,chi_alpha bg i,alpha_pos bg]))
    (by positivity)

lemma cap_common (r : AtTime P bg H p u) (q : AtTime Q bg H p u)
    (e : PairId A.n) (he : e ∈ H.edgeSet) : u e ≤ P.commonTime Q :=
  le_min (r.span _ he).2 (q.span _ he).2

lemma chosen_grid (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (a : Chosen P ch C₀ H) (b : Chosen Q ch C₀ H)
    (sp : Playback P bg p l) (sq : Playback Q bg p l)
    (cells : Cells P Q p)
    (fit : (gaugeAt p l u t₀).Fits (P.commonTime Q))
    (tr : Pins.Tracks H A.T u (trackCost bg Mp ch.B)) :
    Grid (twin P Q) H (gaugeAt p l u t₀) p.M (Tree.ht p.U p.z) u (trackCost bg Mp ch.B)
      A.T (2*eps bg err) (pinLevels bg (p.i+1)) := by
  have v := (pinLevels_pos bg (p.i+1)).le
  have w := pin_level_le bg (p.i+1)
  have vv : pinLevels bg (p.i+1) ≤ 1 := by
    have s := lam_small bg
    norm_num at s
    linarith only [s,w,nu_small bg]
  have wrd := a.word b.toPrefixOK s m
  obtain ⟨G,g,r⟩ := a.boundary
  obtain ⟨G',g',r'⟩ := b.boundary
  have prop := p_diag_selected_path P Q bg h s.cutoff v vv w ch s.base m a.scale a.choice b.choice
    a.clock wrd wrd.left wrd.right wrd.tl wrd.tr wrd.cost a.star b.star a.selected b.selected
    G G' g g' r r'
  have price : (trackCost bg Mp ch.B+2)*A.T ≤ Tdiag (diagTime bg Mp ch.B) bg.T := by
    apply le_trans _ (le_max_right _ _)
    rw [m.2.1]
    exact mul_le_mul_of_nonneg_right (by linarith only [s.time]) bg.hT.le
  refine grid sp sq (twin P Q) fit (P.common_T Q) tr price prop ?_ s.base.powTwo
    (eps_pos bg h).le cells
  intro i j adj mark cell t₁ t₂ vs ws
  have jnt := p_diag_selected_joint P Q bg h s.cutoff v vv w ch s.base m a.scale
    a.choice b.choice a.clock wrd wrd.left wrd.right wrd.tl wrd.tr wrd.cost a.star b.star
    a.selected b.selected G G' g g' r r' adj mark (.inr cell)
  exact (jnt.2 cell vs ws).1

end
end NewtonI.Coordinates

