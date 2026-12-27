import NewtonI.Seed.Recorder

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Seed
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {I J D₀ : Full A.n} {L : LocalTestParams} {u₀ : ℝ → Prop}
  {X₀ : Chart A} {j : ℕ} {b η δ : ℝ}
variable {r : ℕ} {M : SimpleGraph H.verts} {L₀ : List (Sym2 H.verts)}
    {V : H.coe.Subgraph} {x : V.verts} {cut : Option (Sym2 V.verts)}
    {ρ : H.verts → H.verts}
open NewtonI.Forest
abbrev retained (P : Trial A) (ch : FixedChoice bg err h₀) (J : Full A.n) :=
  Pins.underlying (Good P bg h₀ ch.c ch.B J (Singles.tiltFloor P bg))

def CutOK (P : Trial A) (V : H.coe.Subgraph) (cut : Option (Sym2 V.verts)) :=
  ∀ e, cut = some e → e ∈ cyclic V.coe ∧ SyncPin.W P H (embedEdge V e) ≤ P.N^(2*P.L.lam)

structure ReadySeed (P : Trial A) (bg : Background) (err : ℝ) (V : H.coe.Subgraph)
    (x : V.verts) (cut : Option (Sym2 V.verts)) (r : ℕ) (M : SimpleGraph H.verts) : Prop where
  index : r ≤ Gcut bg
  gap : Pins.Gap H P.pinQ P.N (pinLevels bg) r
  mat : M = pinPairs P H (pinLevels bg (r+1))
  pr : CutOK P V cut
  data : ∀ L ρ T, EndData V M (SyncPin.W P H) (SyncPin.clocks P H) P.N (dTree bg err)
    (seedEta bg) (alpha bg) (seedB bg) (Gcut bg) (seedK bg) (pinRates P bg ⟨r,M,L,ρ,T⟩)
    (pinA bg r) (pinB bg r)
  reduce : SeedResult H.coe V x M (SyncPin.W P H) (fun j => P.N^(-pinA bg r j))
    (fun j => P.N^(pinB bg r j)) (pinA bg r) (SyncPin.clocks P H) P.N (Gcut bg) cut

lemma seed_small (bg : Background) : seedEta bg < 1/100 ∧ seedEta bg < (1:ℝ)/3-5*nu bg := by
  have b : seedB bg ≤ nu bg := ((pinLevels_strictAnti bg).antitone
    (Nat.zero_le (Gcut bg+2))).trans ((pinLevels_zero bg).le.trans (nuPin_le_nu bg))
  have u := lam_small bg
  norm_num at u
  unfold seedEta seedTau
  constructor <;> linarith only [u,b,nu_small bg]

lemma seedK_le (bg : Background) (err : ℝ) : seedK bg ≤ k1 bg err := by
  apply le_trans _ (k1_ge_seed bg err)
  unfold seedLimit Reduction.lim
  exact le_trans (Nat.le_add_right _ 2) ((Nat.le_mul_of_pos_left _ (by omega : 0 < Gcut bg+4)).trans
    (Nat.le_add_right _ _))

lemma prepare (s : Stop.Usable P ch C₀ C) (h : Grown P bg I J) (m : H ∈ retained P ch J)
    (eq : V.map H.hom = J) (x : V.verts) (pr : CutOK P V cut) :
    ∃ r M, ReadySeed P bg err V x cut r M := by
  obtain ⟨X,w,rfl⟩ := exists_witness_stamp m
  have hr := witness_rank P (ranks bg err h₀) w
  rw [ranks_g] at hr
  obtain ⟨i,hi,gap⟩ := pin_gap P bg X hr
  have hl : P.L.lam = lam bg := by rw [Trial.L,s.choice]; rfl
  have sc (j : ℕ) (hj : j < 2*(Gcut bg)) :
      0 < pinA bg i j ∧ pinA bg i j < alpha bg ∧ seedB bg ≤ pinB bg i j ∧
      0 < pinB bg i j ∧ pinB bg i j < P.L.lam / 10 ∧
      Sync.size (Gcut bg) (pinB bg i j) ≤ seedK bg := by
    rw [hl]
    obtain ⟨a,b,c,d,e,f,_⟩ := (pinLimits bg).tests i hi j (slot_count hj)
    exact ⟨a,b,c,d,e,f⟩
  let M := pinPairs P X.1.sub (pinLevels bg (i+1))
  have sub : M ≤ X.1.sub.coe := pinPairs_le _ _ _
  have fused := pinPairs_fuse P bg h₀ s.choice X.1.sub i
  obtain ⟨rk,profile,mt,_,reduce⟩ :=
    proposition_reduce_profile P s.stop X (P.marked (nu bg)) hr M sub
      fused (dTree_pos bg h₀) (dTree_lt_tenth bg h₀) (alpha_pos bg) (pinA bg i) (pinB bg i) sc
      (fun J hc ha hn => s.small J hc ha (hn.trans (seedK_le bg err)))
      (fun j hj => by simpa [Trial.cycleSafe] using s.groups i hi j (slot_count hj))
  have ended : Ended P.N (seedEta bg) (alpha bg) (seedB bg) P.eventW
      (Gcut bg) (seedK bg) I (V.map X.1.sub.hom) := eq.symm ▸ h.ended
  refine ⟨i,M,hi,gap,rfl,pr,?_,reduce I V _ (seed_small bg).1 ended ?_ x cut pr⟩
  · intro L ρ T
    refine ⟨⟨P.G.N_one,dTree_pos bg h₀,dTree_lt_tenth bg h₀,sub,mt,rk,
      fun j hj => (sc j hj).2.2.2.2.2,profile⟩,alpha_pos bg,
      transfer_seed V (alpha_pos bg) ended,?_,fun j hj => ⟨(sc j hj).2.1,(sc j hj).2.2.1,rfl⟩⟩
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      have t := P.G.fuse_weight P.L (P.sizes s.stop) (fused a b he)
      have d : P.L.nu = nu bg := by rw [Trial.L,s.choice];rfl
      exact (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one
        (show seedEta bg < (1:ℝ)/3-5*P.L.nu by rw [d];exact (seed_small bg).2)).trans_le t
  · rw [eq]
    intro e he
    rw [← neg_mul]
    exact w.2.2.2.2.1 e he

end
end NewtonI.Seed

