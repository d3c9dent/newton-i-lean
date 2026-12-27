import NewtonI.Restore.Reserve

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Restore
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
open Particles Physical Physical.Trial
variable {A : Cover.Family} {P Q : Trial A}
  {s t r y z Z Y d u₀ : ℝ} {i j k : Fin A.n}

open CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open Sync Reduction.Blocks
variable {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y' : H.verts} {D : ℝ}
variable {R₁ : Inputs P Q d D}
open Replay
open Restoration (stepTime length count_trail change_cost duration_cost linkAt no_repeat)
variable {L : Layout H.verts} {C U M s₀ : ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {m j' : ℕ}

lemma walk_large {v c : ℝ} (p : 0 < v) (w : c ≤ 1) :
    ∀ᶠ n : ℕ in atTop, 2*(100*c*Real.log n+1) ≤ (n:ℝ)^v := by
  have a := (tendsto_rpow_atTop (half_pos p)).comp tendsto_natCast_atTop_atTop
  filter_upwards [a.eventually_ge_atTop 202,eventually_log_le_rpow _ (half_pos p),
    eventually_ge_atTop 1] with n k l hn
  change 202 ≤ (n:ℝ)^(v/2) at k
  have m := mul_le_mul_of_nonneg_right w (Real.log_nonneg
    (show 1 ≤ (n:ℝ) by exact_mod_cast hn))
  have e := mul_le_mul_of_nonneg_right k (Real.rpow_nonneg (Nat.cast_nonneg n) (v/2))
  rw [← Real.rpow_add (show 0 < (n:ℝ) by exact_mod_cast (show 0 < n by omega)),add_halves] at e
  linarith only [e,m,k,l]

lemma reserve_allowance (t : Tight bg err) :
    ∀ᶠ n : ℕ in atTop, allowance n (gamma bg err) (C1choice bg) bg.T ≤ primitive n (bPlus bg) := by
  have g : gamma bg err < bPlus bg := by
    linarith only [gap_eps (le_refl (bPlus bg)) t, eps_pos bg t.1, four_gamma bg t.1]
  filter_upwards [allowance_limit bg.T (C1choice_pos bg) g] with n r
  unfold primitive
  linarith only [r,Real.rpow_nonneg (Nat.cast_nonneg n) (-(1/2:ℝ)+bPlus bg)]

lemma room_large (t : Tight bg err) (hr : Reserved bg err) (hi : m ≤ (Gcut bg))
    (ch : FixedChoice bg err t.1) (U : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family}, Matches bg A n →
      ∀ P : Trial A, P.q = qChoice bg err t.1 → Room P bg m U ch.c := by
  have p := pinLevels_pos bg (m+1)
  have a := (tendsto_rpow_atTop p).comp tendsto_natCast_atTop_atTop
  filter_upwards [a.eventually_ge_atTop 8,eventually_log_le_rpow _ p,
    a.eventually_ge_atTop (2+2*((qChoice bg err t.1).K:ℝ)),a.eventually_ge_atTop (4+bg.H),
    a.eventually_ge_atTop (growth bg U),slow_size bg t.1,walk_large p ch.hc1,reserve_allowance t]
      with n eight log k h o u w r A f P q
  have charge := u f P q
  have price {j : ℕ} (hj : j ≤ ceiling bg) := price_of_reserve hr q hi hj
  have eq : P.N = (n:ℝ) := congrArg Nat.cast f.1
  refine ⟨charge,by rw [eq]; exact eight,by rw [eq]; exact log,
    by rw [q,eq]; exact k,by rw [f.2.2.1,eq]; exact h,price (by unfold ceiling; omega),
    price (by unfold ceiling; omega),?_,price (by unfold ceiling; omega),?_,
    by rw [eq]; exact w,?_⟩
  · have hm : Prefix.profilePower A = bg.p := matches_profile f
    rw [hm]
    apply (mul_le_mul_of_nonneg_right charge.2.2.1 (pow_nonneg (le_trans zero_le_one A.b1) _)).trans
    rw [← pow_succ']
    exact price (by unfold ceiling; omega)
  · rw [q,f.2.1,eq,f.1]; exact r
  · rw [origin_eq charge.2.2.2,eq]; exact o

structure Equipped (bg : Background) {err : ℝ} {h : 0 < err}
    (ch : FixedChoice bg err h) (Mp : ℕ) (C₀ : ℝ) (n : ℕ) : Prop extends Tuned bg ch Mp C₀ n where
  reserved : Reserved bg err
  room : ∀ i ≤ (Gcut bg), ∀ {A : Cover.Family}, Matches bg A n →
      ∀ P : Trial A, P.q = qChoice bg err h → Room P bg i (trackCost bg Mp ch.B) ch.c

theorem equip (bg : Background) (he : 0 < err) (Mp : ℕ) (hc : 2 ≤ C₀) :
    ∃ ch : FixedChoice bg (chosenError bg err) (chosen_pos bg he),
      ∀ n ≥ ch.N0, Equipped bg ch Mp C₀ n := by
  obtain ⟨ch,s⟩ := choose_fixed bg (margin_pos bg he) Mp hc
  have v := take_reserve bg he
  have tr : Tight bg (chosenError bg err) := (s ch.N0 le_rfl).tight
  have z : ∀ᶠ n in atTop, ∀ i ≤ (Gcut bg), ∀ {A : Cover.Family}, Matches bg A n →
      ∀ P : Trial A, P.q = qChoice bg (chosenError bg err) tr.1 →
        Room P bg i (trackCost bg Mp ch.B) ch.c :=
    (Filter.eventually_all_finite (Set.finite_Iic _)).mpr fun i hi =>
      room_large tr v hi ch (trackCost bg Mp ch.B)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((eventually_ge_atTop ch.N0).and z)
  refine ⟨{ch with N0:=N}, fun n hn => ⟨?_,v,(hN n hn).2⟩⟩
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := s n (hN n hn).1
  exact ⟨a,b,c,d,e,f,g,i,j⟩
end
end NewtonI.Restore

