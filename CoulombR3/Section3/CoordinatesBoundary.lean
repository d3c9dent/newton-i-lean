import CoulombR3.Section3.CoordinatesHoles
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


open Sync Reduction.Blocks PinMoment
variable {P Q : GroupSystem n} {V : Set (Fin n)}
variable {T : Twin P Q} {B : ExtendedBackground} {U : Pins.Calibration} {p₁ p : LocalTestParams}
  {A M v w b Y X : ℝ} {H : Full n} {k : ℕ} {S : Set (Sym2 (Fin n))} {t : Pins.Times n}
  {L : Layout H.verts} {D : Path (duration P Q) (Op (State n))} {e : Sym2 H.verts}

variable {F : Finset (Sym2 (Fin n))} {Z ζ α ε c d ρ r : ℝ} {g R K : ℕ}
  {J S₀ U₀ : Finset (Sym2 H.verts)}

open Exterior Repeat

def Sparse (H : Full n) (A ε α : ℝ) (hn : 3 ≤ n) (hp : P.cls = fun _ => 0) :=
  ∀ I ⊆ Icc 0 P.t₁, ∑ e ∈ holes H, amount (edge H hn hp e) I ≤
    A*Real.log n*(2*(n:ℝ)^(2*ε-α))

theorem sparse {δ : ℝ} (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10)
    (ha : 0 < α) (he : 0 < ε) (hz : 2*ε < ζ) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let R := firstRank (K:=K) (by omega) δ (-64)
    α*(R:ℝ) < 1 → ∀ᶠ Z : ℝ in atTop, ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop,
    ∀ (hn : 3 ≤ n) (P : GroupSystem n) (B : ExtendedBackground) (p : LocalTestParams)
      (β γ C A c : ℝ) (hp : Prefix B p β γ C A c P), 0 < A →
    ∀ (F : Finset (Sym2 (Fin n))) (H : Full n),
    let f := labels hn (prefix_info hp).1
    Selected K g R δ α ε ζ d Z n F H (total B A f) (stamps B A f) →
      Sparse H A ε α hn (prefix_info hp).1 := by
  intro g R ar
  filter_upwards [boundary_paper29 hk hd hu ha he ar] with Z q
  intro d dp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (q d dp)] with n h
  intro hn P B p β γ C A c hp hA F H f sel I hI
  have nn : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 1 < (n:ℝ) := by linarith
  have eq : P.N = (n:ℝ) := by
    obtain ⟨_,_,_,_,_,sys,_⟩ := hp
    exact sys.2.2.2.2.1
  have pn : 3 ≤ P.N := eq.symm ▸ nn
  obtain ⟨u,v,l⟩ := physical_weights hp nn hA f
  have lim : ∑ e ∈ holes H, total B A f (embedEdge H e) ≤ 2*(n:ℝ)^(2*ε-α) := by
    obtain ⟨_,J,rfl,pos,rk,sz,budget⟩ := sel
    obtain ⟨bound,touch⟩ := h F (Real.rpow_pos_of_pos (by linarith) ζ)
      (total B A f) u (stamps B A f) v l J pos rk sz budget
    exact holes_sum np hz ha F _ _ u (fun e t => (touch e t).1)
      (fun j hj => (bound j hj).1.trans (bound j hj).2)
  apply le_trans _ (mul_le_mul_of_nonneg_left lim (mul_nonneg hA.le (Real.log_pos np).le))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have x := mass_weight (f (embedEdge H e)) (prefix_info hp).2.1 hA B.hT pn (Tbar:=B.Tbar)
    MeasurableSet.univ hI (subset_univ _)
  rw [omega_weight hp pn hA] at x
  rw [← eq]
  exact x

end
end CoulombR3.Section3.Coordinates
