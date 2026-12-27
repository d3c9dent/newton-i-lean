import CoulombR3.Section2.SyncLags
open Filter SimpleGraph Set MeasureTheory
open scoped Classical Topology
namespace CoulombR3.Section2.Sync
open CoulombR3.Section1
set_option maxHeartbeats 3500000
noncomputable section
variable {N : ℕ} {P : GroupSystem N}

lemma labels_exist (hn : 3 ≤ N) (hc : P.cls = fun _ => 0) (e : Sym2 (Fin N)) :
    ∃ f : LocalEdge P, ¬ e.IsDiag → s(f.left,f.right) = e := by
    induction e using Sym2.inductionOn with
    | _ i j =>
      rcases lt_trichotomy i j with h|rfl|h
      · exact ⟨⟨(i,j),h,by simp [GroupSystem.sim,hc,h.ne]⟩,fun _ => rfl⟩
      · let x : Fin N := ⟨0,by omega⟩
        let y : Fin N := ⟨1,by omega⟩
        have h : x < y := by exact Nat.zero_lt_one
        exact ⟨⟨(x,y),h,by simp [GroupSystem.sim,hc,h.ne]⟩,by simp⟩
      · exact ⟨⟨(j,i),h,by simp [GroupSystem.sim,hc,h.ne]⟩,fun _ => Sym2.eq_swap⟩

def labels (hn : 3 ≤ N) (hc : P.cls = fun _ => 0) (e : Sym2 (Fin N)) :=
  (labels_exist hn hc e).choose

lemma labels_spec (hn : 3 ≤ N) (hc : P.cls = fun _ => 0) (e : Sym2 (Fin N))
    (he : ¬ e.IsDiag) : s((labels hn hc e).left,(labels hn hc e).right) = e := by
  unfold labels
  exact (labels_exist hn hc e).choose_spec he

def prefixW (e : LocalEdge P) (T t A s : ℝ) := (e.omega T t A).real (Iic s)

theorem physical_first_safe (f : Sym2 (Fin N) → LocalEdge P) {T t A : ℝ}
    (h0 : P.t₀ = 0) (hT : 0 < T) (ht : 0 < t) (ha : 0 < A) (hn : 3 ≤ P.N)
    {k : ℕ} {a b ε : ℝ} (hp : 0 < P.t₁)
    (first : ∀ s ∈ Ico 0 P.t₁, ¬ Test (· ≤ ·) ⊤ (fun i => edgeQ (f i) T t A s)
      (fun i => prefixW (f i) T t A s) k a b ε) :
    ¬ Test (· < ·) ⊤ (fun i => edgeQ (f i) T t A P.t₁)
      (fun i => ((f i).omega T t A).real univ) k a b ε := by
  have law i := omega_law (f i) h0 hT ht ha hn
  have eq : (fun i => ((f i).omega T t A).real univ) =
      (fun i => prefixW (f i) T t A P.t₁) := funext fun i => (law i).right.symm
  rw [eq]
  apply first_safe (q:=fun s i => edgeQ (f i) T t A s)
    (w:=fun s i => prefixW (f i) T t A s) (fun i p => (law i).cont p) _ hp first
  intro i
  letI := (law i).finite
  letI := (law i).null
  exact PrefixMass.cdf _

theorem physical_lags (B : ExtendedBackground)
    (params : LocalTestParams) {β γ Cstar A₀ Cprobe : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1 / 20)
    (hCstar : 0 < Cstar) (hA₀ : 0 < A₀) (hCprobe : 0 < Cprobe)
    {K : ℕ} (hk : 10 ≤ K) {δ a b ζ : ℝ} (hd : 0 < δ) (hd' : δ < params.deltaStar)
    (ha : 0 < a) (hab : a < b) (hb : b < params.lam/10)
    (hz : 10*params.lam ≤ ζ) (hu : ζ < 1/100) (ν : ℝ) :
    let R := firstRank (K:=K) (by omega) δ (-64)
    let k := size (firstRank (K:=K) (by omega) δ (-30)) b
    ∀ᶠ B₀ : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ N : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω]
        {S : CharacteristicSample B.toVlasovBackground N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N}
        (hP : IsPhysicalSystem B.toVlasovBackground S ω s P),
        (∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0) →
        (∀ i j : Fin N, i ≠ j → (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) →
        probeGood S (bulkKStar β) Cprobe (dyadicScaleCount N γ) (dyadicScaleList N γ) ω →
        bulkTreeCondition P B.T A₀ (bulkK0 β) →
        bulkArmCondition P B.T A₀ (Nat.floor (probeLog N)) Cstar →
        (∀ e f : LocalEdge P, e.Adj f →
          (e.omega B.T B.Tbar A₀).real univ * (f.omega B.T B.Tbar A₀).real univ ≤
            P.N ^ (1 + params.deltaStar)) →
        NoStrictPhysicalLocalTests P params B.T B.Tbar A₀ →
        ∃ hn : 3 ≤ N,
        let f := labels hn hP.2.2.2.2.2.2.1
        let w := fun i => ((f i).omega B.T B.Tbar A₀).real univ
        let q := fun i => edgeQ (f i) B.T B.Tbar A₀ P.t₁
        let F := Finset.univ.filter (fun i => ¬ i.IsDiag ∧ (f i).initialScale ≤ P.N^(-1/3+ν))
        ∃ h τ : Sym2 (Fin N) → ℝ,
        (∀ i, P.N^ζ < w i → ∃ X : PulseProfile P (f i).left (f i).right,
          X.Q = (f i).initialScale ∧ h i = X.h ∧ τ i = X.tau) ∧
        (∀ {m : ℕ} (wl : Sym2 (Fin N) → Fin m → ℝ), (∀ i j, 0 ≤ wl i j) →
        (∀ i, ∑ j, wl i j = w i) →
        (∀ j ≤ R, rankSum F (weightP (G:=(⊤ : SimpleGraph (Fin N))) (P.N^ζ) c B₀ (Real.log P.N) w wl) j ≤ P.N ^ rankThreshold K δ j) →
        ¬ Test (· < ·) ⊤ q w k (P.N^(-a)) (P.N^b) (P.N^(-2*a)) →
        ∀ D : SimpleGraph (Fin N), graphNullity D ≤ R → ∀ {n : ℕ} (t : Sym2 (Fin N) → ℝ) (E : Fin n → Sym2 (Fin N)),
        Sorted D t E → ∀ J, Shortest (gap (t ∘ E)) R J →
        let U := cyclic (above D w (P.N^ζ))
        U.card ≤ R*k ∧ (∏ j ∈ J, min 1 (P.N^ζ * gap (t ∘ E) j)) ≤
          capFactor (P.N^ζ) w (⊤ : D.Subgraph) * ∏ i ∈ U, (1 + |t i - τ i| / h i)) := by
  intro R k
  obtain ⟨ε,A,L,_,hA,hL,N₀,win⟩ := physical_windows B params hβ hβγ hγ hCstar hA₀ hCprobe
  have hl := params.hlam_lt
  norm_num at hl
  have du : params.deltaStar < 1/10 := by linarith [params.hdelta_lt]
  have bz : b < ζ := by linarith [params.hlam_pos]
  filter_upwards [lemma_2_10_lags hk hd hd' du ha hab bz hu hA hL] with B₀ u
  intro c hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (u c hc),eventually_ge_atTop N₀,
    eventually_ge_atTop (3:ℕ)] with N l hn hn3
  intro Ω _ S ω s P hP hstate hsep hprobe htree harm hlocaltree htest
  have ww := win hn hP hstate hsep hprobe htree harm hlocaltree htest
  refine ⟨hn3,?_⟩
  intro f w q F
  rw [← hP.2.2.2.2.1] at l
  have n3 : 3 ≤ P.N := by rw [hP.2.2.2.2.1]; exact_mod_cast hn3
  have large (i) (hi : P.N^ζ < w i) := (ww (f i)).2.1
    ((ww (f i)).1 ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ P.N)
      (by linarith [params.hlam_pos] : 2*params.lam ≤ ζ)).trans hi.le))
    ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ P.N)
      (by linarith [params.hlam_pos] : (-1/10:ℝ) ≤ ζ)).trans hi.le)
  let h := fun i => if hi : P.N^ζ < w i then (large i hi).choose.h else 1
  let τ := fun i => if hi : P.N^ζ < w i then (large i hi).choose.tau else 0
  refine ⟨h,τ,?_,?_⟩
  · intro i hi
    exact ⟨_,(large i hi).choose_spec.1,dif_pos hi,dif_pos hi⟩
  intro m wl hp hs hr safe
  apply l F w (fun _ => measureReal_nonneg) wl hp hs hr q
    (fun i => (omega_law (f i) hP.2.2.1 B.hT B.hTbar hA₀ n3).mono _) safe h τ
  intro i hi
  dsimp only [h,τ]
  rw [dif_pos hi,dif_pos hi]
  exact ⟨(large i hi).choose.h_pos,(large i hi).choose_spec.2⟩

end
end CoulombR3.Section2.Sync


