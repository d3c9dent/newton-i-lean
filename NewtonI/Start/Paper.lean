import NewtonI.Start.Strict
import NewtonI.Count.Ranks

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Sym2
namespace NewtonI.Start
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start Reduction
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 1200
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}
  {b σ ζ ν ξ α κ c δ : ℝ} {x : V → Pt} {w : Sym2 V → ℝ}
  {J : Finset (Sym2 V)} {e : Sym2 V}

open NewtonI.Particles Physical Physical.Trial Weights Timing
variable {U : Cover.Family} {P : Trial U} {e₀ f₀ : Edge U.n}
  {i j : Fin U.n} {l : PairId U.n} {S : Ranks}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200
variable {bg : Physical.Background} {err : ℝ} {he : 0 < err}
  {a : ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

def cut (bg : Physical.Background) :=
  min ((testParams bg).sigma/2) (min (bCyc bg) (pinLimits bg).low)

lemma cut_pos (bg : Physical.Background) : 0 < cut bg :=
  lt_min (half_pos (testParams bg).sigma_pos) (lt_min (bCyc_pos bg) (pinLimits bg).pos)

lemma cut_bound (bg : Physical.Background) : cut bg ≤ (testParams bg).sigma/2 :=
  min_le_left _ _

lemma cut_cost (bg : Physical.Background) : cut bg ≤ 1/10 ∧ (testParams bg).sigma ≤ 1/10 := by
  have p := small_parameters _ (cut_bound bg)
  exact ⟨p.1,p.2.2.2.2.2.2⟩

/-- A good sample at time zero, before a trajectory or stopping time is chosen. -/
def Admitted (F : NewtonBackground) (bg : Physical.Background) (err a : ℝ) (n : ℕ) :=
  {x : Fin n → Pt |
    Safe F n (Rcut bg) a (cut bg) (testParams bg).sigma (dRank bg err)
      (kappa bg err) (xi bg err) x ∧
    a * Real.log n ≤ (n:ℝ)^((testParams bg).sigma/4)}

def fee (F : NewtonBackground) (bg : Physical.Background) (err a : ℝ) (n : ℕ) :=
  startFee F (Rcut bg) a (cut bg) (testParams bg).sigma (dRank bg err) (xi bg err) n

lemma admit_at_zero (ok : P.P.x ∈ Admitted F bg err a U.n) (h : P.P.s = 0)
    (q : P.q = qChoice bg err he) (a₀ : P.P.a.A₀ = a) :
    Clear P (ranks bg err he) (cut bg) (alpha bg) (xi bg err) := by
  have t : P.L = testParams bg := by rw [Trial.L,q]; rfl
  have y : U.b = P.N ^ kappa bg err := by rw [P.scale,q]; rfl
  refine strict (F:=F) h ?_ y ?_ ?_ (zeta_small bg).le (Count.small_nu bg)
    (Count.min_rank bg) (alpha_pos bg).le (Count.small_alpha bg)
  · rw [ranks_r,t,a₀]
    exact ok.1
  · rw [t];exact cut_bound bg
  rw [t,a₀]
  exact ok.2

theorem start_large (F : NewtonBackground) (bg : Physical.Background) (he : 0 < err)
    (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, iid F (Fin n) (Admitted F bg err a n)ᶜ ≤
      fee F bg err a n := by
  have q := (testParams bg).sigma_pos
  filter_upwards [failure_bound F (Rcut bg) ha (cut_pos bg) (cut_cost bg).1 q.le
    (cut_cost bg).2 (dRank_lt_tenth bg he).le (Count.small_kappa bg he) (Count.charge_gap bg he),
    eventual_log_cost a (div_pos q (by norm_num : (0:ℝ) < 4))] with n y w
  refine le_trans (measure_mono ?_) y
  exact fun _ h u => h ⟨u,w⟩

lemma fee_zero (F : NewtonBackground) (bg : Physical.Background) (he : 0 < err) (a : ℝ) :
    Tendsto (fee F bg err a) atTop (𝓝 0) :=
  (fee_limit F (Rcut bg) a (cut_pos bg) (cut_cost bg).2 (dRank_pos bg he)
    (xi_pos bg he)).comp tendsto_natCast_atTop_atTop

/-- §8.1 p:start. Both graph inequalities hold strictly and simultaneously
for all stamp penalties c,B. There is no stopping or rank-control hypothesis. -/
theorem p_start (F : NewtonBackground) (bg : Physical.Background) (he : 0 < err)
    (ha : 0 < a) :
    Tendsto (fee F bg err a) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, iid F (Fin n) (Admitted F bg err a n)ᶜ ≤ fee F bg err a n ∧
      ∀ {U : Cover.Family}, U.n = n → ∀ P : Trial U,
        P.P.x ∈ Admitted F bg err a U.n → P.P.s = 0 → P.q = qChoice bg err he →
        P.P.a.A₀ = a → Clear P (ranks bg err he) (cut bg) (alpha bg) (xi bg err) := by
  refine ⟨fee_zero F bg he a,?_⟩
  filter_upwards [start_large F bg he ha] with n f
  refine ⟨f,?_⟩
  intro U _ P u t q b
  exact admit_at_zero u t q b

end
end NewtonI.Start

