import CoulombR3.Section3.CoordinatesPresent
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


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
attribute [local irreducible] wide levels fine size

structure Range where
  K : ℕ
  δ : ℝ
  δ' : ℝ
  α : ℝ
  ζ : ℝ
  β : ℝ
  γ : ℝ
  C : ℝ
  c : ℝ
  p : LocalTestParams
  hk : 10 ≤ K
  hd : 0 < δ
  hd' : δ < δ'
  hu : δ' < 1/10
  ha : 0 < α
  hz : 10*p.lam ≤ ζ
  hu' : ζ < 1/100
  hβ : 0 < β
  hβγ : β < γ
  hγ : γ < 1/20
  hC : 0 < C
  hc : 0 < c
  hα : p.nu < α/100
  ar : α*(firstRank (K:=K) (le_trans (by decide : 1 ≤ 10) hk) δ (-64):ℝ) < 1

namespace Range
variable (w : Range)

def g := firstRank (K:=w.K) (le_trans (by decide : 1 ≤ 10) w.hk) w.δ (-30)
def R := firstRank (K:=w.K) (le_trans (by decide : 1 ≤ 10) w.hk) w.δ (-64)
def ν := levels w.g w.α w.p.nu
def q := param w.ha w.p w.g
def lo (i : ℕ) := fine w.g w.α (w.ν i)
def hi (i : ℕ) := wide w.g w.α (w.ν i)
def base := w.q (w.g+1)
def σ := w.p.chi/5
def J := Pins.Powers.count w.g

lemma active : 0 < w.J := by unfold J Pins.Powers.count; omega
lemma initial : w.q 0 = w.p := by simp only [q,param,levels_first]
lemma start : w.ν 0 = w.p.nu := levels_first ..
lemma mono : StrictAnti w.ν := decrease w.ha w.p.hnu_pos w.g
lemma limit (i : ℕ) : (w.q i).chi/5 ≤ min w.α w.σ := by
  have b : (w.q i).nu ≤ w.p.nu := (w.mono.antitone (Nat.zero_le i)).trans_eq w.start
  unfold σ LocalTestParams.chi
  exact le_min (by linarith [w.hα,w.ha]) (by linarith)
lemma lower : 0 < w.σ := by unfold σ; positivity [w.p.chi_pos]
lemma upper : w.σ < w.ζ := by
  unfold σ LocalTestParams.chi
  linarith [w.p.hlam_pos,w.hz,w.p.hnu_lt]

def Tiny (ε : ℝ) := 0 < ε ∧ ε ≤ w.ν (w.g+1) ∧ ε < min w.α w.σ/100
lemma small : ∀ᶠ ε : ℝ in 𝓝[>] 0, w.Tiny ε := by
  have e : 0 < w.ν (w.g+1) := levels_pos w.ha w.p.hnu_pos _ _
  have h : 0 < min w.α w.σ/100 := by positivity [w.lower,w.ha]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds e),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with ε hp he hu
  exact ⟨hp,le_of_lt he,hu⟩

variable {w} {ε : ℝ}
lemma Tiny.zeta (e : w.Tiny ε) : 2*ε < w.ζ := by
  linarith [e.2.2,min_le_right w.α w.σ,w.upper,e.1]
lemma Tiny.cap (e : w.Tiny ε) : ε < 1/10 := by linarith [e.zeta,w.hu']

def powers (e : w.Tiny ε) (i : ℕ) (h : i ≤ w.g) :=
  Pins.Powers.list w.ha w.p.hnu_pos e.1 e.2.1 i h

variable (w)
def Prefixes (B : ExtendedBackground) (A : ℝ) (P : GroupSystem n) :=
  PrefixList B w.p w.ha w.g w.β w.γ w.C A w.c P
def Clean (B : ExtendedBackground) (A : ℝ) (f : Sym2 (Fin n) → LocalEdge P) :=
  ∀ i ≤ w.g, ∀ j < w.J, ¬ Pins.Powers.test B A f w.g w.α w.p.nu i j
def Selected (B : ExtendedBackground) (A ε D Z : ℝ) (H : Full n)
    (f : Sym2 (Fin n) → LocalEdge P) :=
  ChosenGraph B A w.K w.g w.R w.δ w.α ε w.ζ D Z w.ν H f

variable {w}
lemma Prefixes.first (p : w.Prefixes B A P) : Prefix B w.p w.β w.γ w.C A w.c P := by
  rw [← w.initial]
  exact p 0 (Nat.zero_le _)
end Range

end
end CoulombR3.Section3.Coordinates
