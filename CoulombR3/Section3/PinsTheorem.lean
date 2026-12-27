import CoulombR3.Section3.PinsJoint
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2300000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}



/-- Lemma l:goodtimes. Both alternatives of §2.9, including the seed tilt,
with the particle measures, all exclusions and the original selected witnesses.
The constants for the centre bands precede A. The integration can later be
restricted by any compatible prescription and synchronized short paths. -/
theorem lemma_3_4_goodtimes (B : ExtendedBackground) {β γ : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20) :
    ∃ u : Calibration, u.available B β ∧ ∃ M : ℝ, 1 ≤ M ∧
    ∀ (p : LocalTestParams) {K : ℕ} {δ α ε d : ℝ} (_hk : 10 ≤ K),
    0 < δ → δ < 1/10 → 0 < α → 0 < ε → ε < α/10 →
    let g := firstRank (K:=K) (by omega) δ (-30)
    let r := firstRank (K:=K) (by omega) δ (-64)
    α*(r:ℝ) < 1 →
    (∀ j < r, α < rankThreshold K δ j - rankThreshold K δ (j+1)) →
    ∀ (k : ℕ) (ν : ℕ → ℝ), Slots g ν d → ν (g+1) = p.nu →
    ∀ᶠ L : ℝ in atTop, ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c < c₀ →
    ∀ {C A probe : ℝ}, 0 < C → 0 < A → 0 < probe →
    ∃ D d₀ : ℝ, 0 < D ∧ 0 < d₀ ∧
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 3 ≤ (n:ℝ)) (P : GroupSystem n),
    Prefix B p β γ C A probe P →
    Timetable P B u p A d M ∧
    (∃ X : PhysicalLocalConclusion P B p A u.ε D d₀, X.profile = u.peak B ∧
      ∀ e : LocalEdge P, P.N^(-p.chi) ≤ u.angle B e → P.N^(-1/10:ℝ) ≤ weight B A e) ∧
    ∀ (f : Sym2 (Fin n) → LocalEdge P) (ζ : ℝ),
    let F := actualF f ν
    let w := total B A f
    let l := stamps B A f
    let W := weightP (G:=(⊤ : SimpleGraph (Fin n))) ((n:ℝ)^ζ) c L (Real.log n) w l
    (∀ j ≤ r, rankSum F W j ≤ (n:ℝ) ^ rankThreshold K δ j) →
    ∀ (J : Full n) (a s : ℕ → ℝ),
    Mode K k r (n:ℝ) δ α ((n:ℝ)^ζ) F w W J a s →
    let Y := Witness K g r (n:ℝ) δ α ε c L F w W J s
    (∀ H ∈ underlying Y, Exterior.Selected K g r δ α ε ζ c L (n:ℝ) F H w l) ∧
    GoodTimes B u p A d M f hn L ζ (selectionZ F J r a W) g ν a Y := by
  obtain ⟨u,hu⟩ := Calibration.exists_available B β
  obtain ⟨M,hm,table⟩ := timetable hβ hβγ hγ hu
  refine ⟨u,hu,M,hm,?_⟩
  intro p K δ α ε d hk hd hu hp he he' g r ar gaps k ν slots last
  filter_upwards [selection_exact hk hd hu hp he he' k slots.1 ar gaps] with L choose
  obtain ⟨c₀,hc,_,sel⟩ := choose
  refine ⟨c₀,hc,?_⟩
  intro c cp small C A probe hC ha hpr
  obtain ⟨D,d₀,hD,h₀,raw⟩ := table p hC ha hpr slots.1 (last ▸ slots.d_lt le_rfl)
  refine ⟨D,d₀,hD,h₀,?_⟩
  filter_upwards [raw,tendsto_natCast_atTop_atTop.eventually (sel c cp small)] with n data pick
  intro hn P pref
  obtain ⟨t,h⟩ := data P pref
  refine ⟨t,h,?_⟩
  intro f ζ F w l W sums J a s mode Y
  constructor
  · intro H hH
    obtain ⟨X,⟨_,rk,sz,extn,_,pos⟩,eq⟩ := (underlying_iff Y _).mp hH
    exact ⟨sums,X,eq,pos,rk,sz,extn⟩
  let μ := lawOf B A ∘ f
  let _ : ∀ j, IsFiniteMeasure (μ j) := fun j => (t.law (f j)).finite
  apply paid_times t hn slots (fun _ ok => ok.2.1)
  refine pick hn B.T B.hT F actualF_ambient ζ μ (exceptions B u p A d ∘ f)
    (fun j _ => accepted_limit B u p A d (f j) t.maxTime)
    (fun j => exceptions_meas B u p A d (f j) t.h0)
    (fun j _ => (t.law (f j)).pos) ?_ w l
    (fun j _ => omega_weight pref t.large ha (f j))
    (fun j _ => pin_bin t hn (f j)) sums J a s mode
  intro j _
  have v := t.rare (f j)
  rw [t.size] at v
  exact v


end
end CoulombR3.Section3.Pins
