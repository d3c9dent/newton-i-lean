import CoulombR3.Section3.PinsReduction
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2300000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}



/-- The same constants and the same option-valued profile work on all slots. -/
def Listed (B : ExtendedBackground) (u : Calibration) (p : LocalTestParams) {α : ℝ}
    (ha : 0 < α) (g : ℕ) (A : ℝ) (D d₀ : ℕ → ℝ) (P : GroupSystem n) :=
  ∀ i ≤ g+1,
    let q := Powers.param ha p g i
    ∃ X : PhysicalLocalConclusion P B q A u.ε (D i) (d₀ i), X.profile = u.peak B ∧
      ∀ e : LocalEdge P, P.N^(-q.chi) ≤ u.angle B e → P.N^(-1/10:ℝ) ≤ weight B A e

theorem listed {B : ExtendedBackground} {u : Calibration} {α β γ C A c : ℝ}
    (ha : 0 < α) (p : LocalTestParams) (g : ℕ)
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20)
    (hC : 0 < C) (hA : 0 < A) (hc : 0 < c)
    (avail : u.available B β) :
    ∃ D d₀ : ℕ → ℝ, (∀ i, 0 < D i) ∧ (∀ i, 0 < d₀ i) ∧
      ∀ᶠ n : ℕ in atTop, ∀ P : GroupSystem n,
      (∀ i ≤ g+1, Prefix B (Powers.param ha p g i) β γ C A c P) →
      Listed B u p ha g A D d₀ P := by
  choose D d₀ hd hd₀ h using fun i => calibrated u avail (Powers.param ha p g i)
    hβ hβγ hγ hC hA hc
  refine ⟨D,d₀,hd,hd₀,?_⟩
  have all := (Filter.eventually_all_finite (Set.finite_Iic (g+1))).mpr (fun i _ => h i)
  filter_upwards [all] with n w P hp i hi
  exact w i hi P (hp i hi)

open Reduction Reduction.Blocks
namespace Powers
attribute [local irreducible] wide levels fine size

def test (B : ExtendedBackground) (A : ℝ) (f : Sym2 (Fin n) → LocalEdge P)
    (g : ℕ) (α x : ℝ) (i j : ℕ) :=
  let b := wide g α (levels g α x i) j
  let a := fine g α (levels g α x i) j
  Test (· < ·) ⊤ (qtime B A f) (fun e => weight B A (f e))
      (size g b) (P.N^(-a)) (P.N^b) (P.N^(-(2*a)))

/-- Feeding the hierarchy and the accepted graph into the actual contraction,
pruning and restoration theorem. Includes both ordinary and seeded branches. -/
theorem install {B : ExtendedBackground} (p : LocalTestParams) {K : ℕ}
    {α δ δ' : ℝ} (hk : 10 ≤ K) (ha : 0 < α) (hd : 0 < δ) (hl : δ < δ') (hu : δ' < 1/10) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let r := firstRank (K:=K) (by omega) δ (-64)
    let ν := levels g α p.nu
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∃ k : ℕ, ∀ᶠ L : ℝ in atTop, ∀ c : ℝ, 0 < c →
      ∀ᶠ n : ℕ in atTop, ∀ {A d M ζ ε β γ C probe : ℝ} {P : GroupSystem n} {u : Calibration}
      (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) {D d₀ : ℕ → ℝ}
      (_ : Slots g ν d)
      (_ : Timetable P B u (param ha p g (g+1)) A d M)
      (_ : Listed B u p ha g A D d₀ P)
      (_ : Prefix B (param ha p g (g+1)) β γ C A probe P),
      let f := labels hn hc
      ∀ H : Full n, Exterior.Selected K g r δ α ε ζ c L n (actualF f ν) H
        (total B A f) (stamps B A f) →
      (∀ i ≤ g, ∀ j < count g, ¬ test B A f g α p.nu i j) →
      ∀ i ≤ g, Gap H (fun e => (f e).initialScale) P.N ν i →
      ∃ X : Graphs n, X.1.sub = H ∧ stampedRank (actualF f ν) X.1 < g ∧
        Reduced B (param ha p g i) A α b₀ g k hn hc X (ν (i+1))
          (fine g α (ν i)) (wide g α (ν i)) := by
  intro g r ν
  obtain ⟨b₀,bp,k,list⟩ := tests g ha p
  refine ⟨b₀,bp,k,?_⟩
  filter_upwards [small_tree29 hk hd (hl.trans hu) hl k] with L bd
  intro c cp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (bd c cp)] with n small
  intro A d M ζ ε β γ C probe P u hn hc D d₀ slots t cl pref f H sel safe i hi gap
  obtain ⟨sum,X,rfl,_,rank,_⟩ := sel
  obtain ⟨loc,_⟩ := cl i (by omega)
  refine ⟨X,rfl,rank,(reduce_gap (b₀:=b₀) (k:=k) t hn hc loc X slots rank hi gap rfl
    (hd.trans hl) hu ha (fine g α (ν i)) (wide g α (ν i)) ?_ ?_ ?_).1⟩
  · intro j hj
    obtain ⟨a,b,c,d,e,f,_⟩ := list i hi j (show j < count g by unfold count; omega)
    exact ⟨a,b,c,d,e,f⟩
  · have np : 3 ≤ (n:ℝ) := by exact_mod_cast hn
    obtain ⟨pos,nn,eq⟩ := Exterior.physical_weights pref np t.pos f
    have mass : (fun e => weight B A (f e)) = total B A f :=
      funext fun e => omega_weight pref t.large t.pos (f e)
    intro J con ac sizeJ
    change (∏ e ∈ edges J, (fun e => weight B A (f e)) e) ≤ _
    rw [mass,t.size]
    exact small _ (show 0 < (n:ℝ)^ζ by positivity) _ (fun e => (pos e).le) _ nn eq sum J con ac sizeJ
  intro j hj
  exact safe i hi j (by unfold count; omega)
end Powers


end
end CoulombR3.Section3.Pins
