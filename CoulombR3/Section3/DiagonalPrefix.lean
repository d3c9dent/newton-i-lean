import CoulombR3.Section3.DiagonalPaper
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 3000000
variable {V : Type} [Fintype V]

open Exterior Filter

def eligible {n : ℕ} {P Q : GroupSystem n} (f : Sym2 (Fin n) → LocalEdge P)
    (g : Sym2 (Fin n) → LocalEdge Q) (ν : ℝ) (e : Sym2 (Fin n)) :=
  (f e).initialScale ≤ (n:ℝ)^(-(1/3:ℝ)+ν) ∧
  (g e).initialScale ≤ (n:ℝ)^(-(1/3:ℝ)+ν)

theorem physical_elapsed (B : ExtendedBackground) (p : LocalTestParams)
    {K : ℕ} {δ α ε ζ : ℝ} (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10)
    (ha : 0 < α) (he : 0 < ε) (he1 : ε ≤ 1) (hz : 2*ε < ζ)
    {β γ C c : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20) (hC : 0 < C) (hc : 0 < c) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let R := firstRank (K:=K) (by omega) δ (-64)
    α*(R:ℝ) < 1 → ∀ᶠ Z : ℝ in atTop, ∀ d : ℝ, 0 < d → ∀ T : ℝ, 0 < T →
    ∃ Amax : ℝ, 0 < Amax ∧ ∀ A : ℝ, 0 < A → A ≤ Amax → ∀ᶠ n : ℕ in atTop,
    ∀ (hn : 3 ≤ n) (P Q : GroupSystem n) (hp : Prefix B p β γ C A c P)
      (hq : Prefix B p β γ C A c Q) (F : Finset (Sym2 (Fin n))) (H : Full n),
      let f := labels hn (prefix_info hp).1
      let v := labels hn (prefix_info hq).1
      let N := (n:ℝ)
      let s := min P.t₁ Q.t₁
      let r : Rules (Fin n) := ⟨H,F,∅,⌈d*Real.log N⌉₊,0,K,g,δ⟩
      Selected K g R δ α ε ζ d Z N F H (total B A f) (stamps B A f) →
      Selected K g R δ α ε ζ d Z N F H (total B A v) (stamps B A v) →
      Uniform r s T N ε p.nu (kernels f v) (eligible f v p.nu) := by
  intro g R ar
  obtain ⟨Cm,cm,mom⟩ := prefix_moments B p hβ hβγ hγ hC hc (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨Cs,cs,ext⟩ := physical_mass B p hβ hβγ hγ hC hc
  filter_upwards [prepare_bags hk hd hu ha he hz ar] with Z prep
  intro d dp T ht
  obtain ⟨Amax,mx,fac⟩ := choose_strength ht cs dp he he1 R Cm
  refine ⟨Amax,mx,?_⟩
  intro A ap au
  obtain ⟨U,up,mutu⟩ := pair_mass B p hβ hβγ hγ hC hc ap
  obtain ⟨n₀,wm⟩ := mom A ap
  have vn : p.nu ≤ 1 := by
    have h := p.hlam_lt
    norm_num at h
    linarith [p.hnu_lt]
  have b : 1 ≤ freeCost T := by unfold freeCost; linarith
  have big := ((tendsto_rpow_atTop he).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (prep d dp),
    tendsto_natCast_atTop_atTop.eventually (fac A ap au),
    tendsto_natCast_atTop_atTop.eventually (log_overhead R Cm up ht.le b he dp),
    big,ext A ap,mutu,eventually_ge_atTop n₀] with n sel fact cnt hnε mass pair en
  intro hn P Q hp hq F H f v N s r x y
  have hn3 : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn2 : 2 ≤ N := by unfold N; linarith
  obtain ⟨wp,nn,sw⟩ := physical_weights hp hn3 ap f
  obtain ⟨wq,qq,sq⟩ := physical_weights hq hn3 ap v
  have one := sel F H _ wp _ nn sw x
  have two := sel F H _ wq _ qq sq y
  have hfin : Uniform r s T N ε p.nu (kernels f v) (eligible f v p.nu) := by
    refine uniform_of_physical (joint:=eligible f v p.nu) (w:=joinedWeight (total B A f) (total B A v)) one.1
      (fun e => Real.sqrt_nonneg _) (fun J _ _ _ tr =>
        join_bags (fun e => (wp e).le) (fun e => (wq e).le) (one.2 J tr) (two.2 J tr))
      fact (zero_le_one.trans cm) cs ap up hn2 he he1 ha hnε p.hnu_pos.le vn cnt
      (wm n en hn P Q hp hq) (mass hn P Q hp hq) ?_ (physical_bounded hn hp hq)
    exact fun e h => pair P Q hp hq (f e) (v e) h.1 h.2
  exact @hfin

end
end CoulombR3.Section3.Diagonal
