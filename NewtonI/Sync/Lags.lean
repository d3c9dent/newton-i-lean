import NewtonI.Sync.Graph

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D K r ρ a b ζ : ℝ}

open Sync
abbrev smallTrees (k : ℕ) (d : ℝ) :=
  ∀ J : (⊤ : SimpleGraph (Fin A.n)).Subgraph,
    J.Connected → J.coe.IsAcyclic → J.edgeSet.ncard ≤ k →
    ∏ l ∈ (Set.toFinite J.edgeSet).toFinset, R.eventW l ≤ R.N^(1+d)

lemma sync_central (s : R.Stopped) (hz : 10*R.L.lam ≤ ζ) {l : PairId A.n}
    (hw : R.N^ζ < R.eventW l) :
    Central R.eventQ R.eventH R.eventT R.K R.K l := by
  have hi := (R.G.classification R.L R.ready.sizes.1 s.tests).1 (R.label l)
    ((Real.rpow_le_rpow_of_exponent_le R.one (show 2*R.L.lam ≤ ζ by linarith [R.L.hlam_pos])).trans hw.le)
  have hh : R.N^(-1/10:ℝ) ≤ R.eventW l :=
    (Real.rpow_le_rpow_of_exponent_le R.one (by linarith [R.L.hlam_pos] : -(1:ℝ)/10 ≤ ζ)).trans hw.le
  obtain ⟨inc,width⟩ := R.central_span s hi hh
  have he := inc (show R.eventQ l (1/2) ∈ Icc (R.eventQ l (1/10)) (R.eventQ l (9/10)) from
    ⟨R.event_mono l (by norm_num),R.event_mono l (by norm_num)⟩)
  refine ⟨R.G.hh _,width,?_⟩
  change |R.quant (R.label l) (1/2)-R.G.τ (R.label l)| ≤ R.K*R.G.h (R.label l)
  change R.quant (R.label l) (1/2) ∈ _ at he
  exact abs_le.mpr ⟨by linarith [he.1],by linarith [he.2]⟩

def lagCost (a : ℝ) := R.K*R.N^(-2*a) ≤ 1/4 ∧ (2*R.K*R.K+1)*R.N^(-2*a) < 1/2

theorem lemma_lags (s : R.Stopped) (hz : 10*R.L.lam ≤ ζ) (hz' : ζ < 1/100)
    (hd : 0 < d) (hu : d < 1/10) (ha : 0 < a) (hab : a < b) (hb : b < R.L.lam/10)
    (g : ℕ) (hc : R.lagCost a) (tree : R.smallTrees (size g b) d)
    (safe : R.cycleSafe (size g b) a b)
    {D : SimpleGraph (Fin A.n)} {m : ℕ} {z : PairId A.n → ℝ} {E : Fin m → PairId A.n}
    (ho : Sorted D z E) (hr : graphNullity D ≤ k)
    {J : Finset (Fin (m-1))} (hj : Shortest (Sync.gap (z ∘ E)) k J) :
    let U := cyclic (above D R.eventW (R.N^ζ))
    U.card ≤ k*size g b ∧ (∏ j ∈ J, min 1 (R.N^ζ * Sync.gap (z ∘ E) j)) ≤
      capFactor (R.N^ζ) R.eventW (⊤ : D.Subgraph) *
        ∏ l ∈ U, (1 + |z l - R.eventT l| / R.eventH l) := by
  have hp := R.L.hlam_pos
  have hz₀ : 0 < ζ := by linarith
  have hh : b ≤ ζ := by linarith
  have kp := (R.sizes s).one
  apply lag_integrated (k:=size g b) ho hr hj (Real.rpow_pos_of_pos R.nn _)
    (Real.rpow_le_rpow_of_exponent_le R.one hh) (zero_le_one.trans kp)
    (zero_le_one.trans kp) hc.1 hc.2 R.eventW (fun _ _ => (R.event_pos _).le)
    R.eventQ R.event_mono R.eventH R.eventT
  · exact fun _ he => R.sync_central s hz (mem_above.mp he).2
  · intro S hS
    obtain ⟨u,v⟩ := loop_above hS
    have hk : 1+d ≤ ((size g b-1:ℕ):ℝ)*ζ := by
      have h₁ : 10^4*((g:ℝ)+1)^2 ≤ (size g b:ℝ)*b := (div_le_iff₀ (ha.trans hab)).mp (Nat.le_ceil _)
      have h₂ : 10000 ≤ (size g b:ℝ)*ζ := by
        nlinarith [Nat.cast_nonneg (α:=ℝ) g,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (size g b))]
      have h₃ : (size g b:ℝ) ≤ ((size g b-1:ℕ):ℝ)+1 :=
        by exact_mod_cast (show size g b ≤ (size g b-1)+1 by omega)
      linarith [mul_le_mul_of_nonneg_right h₃ hz₀.le]
    exact (loop_small R.G.N_one hz₀ (by linarith) hk _ tree S (loop_mono le_top u) v).le
  · rintro ⟨S,u,v,x,y,z⟩
    exact safe ⟨S,loop_mono le_top u,y,z,.inl ⟨v,x⟩⟩

end
end NewtonI.Physical.Trial
