import NewtonI.Coordinates.Order

open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

open SimpleGraph Sync Reduction.Blocks PinMoment
variable {T : Twin P Q} {Y X δ σ ρ r : ℝ} {H : Full A.n}
  {D : Orbit.Path (P.commonTime Q) (Op (CoulombR3.Section2.Particles.State A.n))}
  {L : Layout H.verts} {F R : SimpleGraph H.verts} {d : H.verts → ℕ}
  {e : Sym2 H.verts} {E J Z S₀ : Finset (Sym2 H.verts)}
open Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Forest
variable {bg : Background} {p : PinLedger.Plan H} {u : PairId A.n → ℝ}
  {a b c B α ε m : ℝ} {k : Trial.Ranks}
open Replay
open CoulombR3.Section3.Coordinates.Tree
attribute [local instance high] Replay.liveEq
variable {l : List (Move H.verts)} {i j : ℕ} {t₀ : H.verts → ℝ}
open CoulombR3.Section3.Coordinates
lemma physical_guard (g : CoulombR3.Section3.Coordinates.Guard L R Z e) :
    NewtonI.Coordinates.Guard L R Z e := by
  obtain ⟨⟨B,c,no,sup⟩,f⟩ := g
  refine ⟨⟨B,⟨c.blocks,c.parent⟩,no,sup⟩,fun i j eq => ?_⟩
  rcases f i j eq with ⟨B,c,no,m⟩|r
  · exact .inl ⟨B,⟨c.blocks,c.parent⟩,no,m⟩
  exact .inr r

def Weld (p : PinLedger.Plan H) (L : Layout H.verts) (u : PairId A.n → ℝ) :=
  ∀ x y, s(x,y) ∈ p.U.edgeSet → s(x,y) ∉ p.M.edgeSet → L.Link x y (clock H u s(x,y))

lemma weld (b : Basis L p.U p.M p.z u t₀) : Weld p L u :=
  fun i j m n => Tree.Basis.listed _ b m n i j rfl

lemma batch_bill (est : ChordEstimate P Q bg p u i)
    (ac : p.U.IsAcyclic) (wf : (↑p.paths : Set _) ⊆ p.U.edgeSet) (w : Weld p L u)
    (l : Check L p.M (pinRates P bg p) i Z (.group E))
    (r : Check L p.M (pinRates Q bg p) i Z (.group E))
    (fit : L.Fits (P.commonTime Q)) (reg : (L.matrix T.ha D).det ≠ 0)
    (dyn : Dynamic D) (y : L.Bound T.ha D Y) :
    L.Cost T.ha D (T.pile E) 0 (batch E.card (pinA bg p.i i) P.N) Y := by
  have single (e) (he : e ∈ E) :
      L.Cost T.ha D (T.term e) 0 (4*P.N^(-3*pinA bg p.i i/2)) Y := by
    obtain ⟨C,c,h,f⟩ := l e he
    obtain ⟨C',c',_,f'⟩ := r e he
    have eq : C = C' := circuit_unique ac c.mem c.loop
      (fun _ hf ne => wf (f (Finset.mem_erase.mpr ⟨ne,hf⟩))) c'.mem c'.loop
      (fun _ hf ne => wf (f' (Finset.mem_erase.mpr ⟨ne,hf⟩)))
    subst C'
    exact Twin.chord est c c' h f (fun x y h => w x y (wf (f h))) fit reg dyn y
  simpa only [Twin.pile,batch,Finset.sum_const,nsmul_eq_mul,mul_zero] using
    Layout.Cost.sum E T.term (fun _ => 0) (fun _ => 4*P.N^(-3*pinA bg p.i i/2)) single

variable {g : ℝ} {s : Move H.verts}

theorem insert_move (est : Estimates P Q bg p u) (hi : i < Pins.Powers.count (Gcut bg))
    (ac : p.U.IsAcyclic) (wf : (↑p.paths : Set _) ⊆ p.U.edgeSet) (w : Weld p L u)
    (o : L.Rooted p.M d) (fit : L.Fits (P.commonTime Q))
    (budget : Slot 2 (pinA bg p.i i) (pinB bg p.i i) (P.L.chi/5) g P.N δ)
    (lft : Check L p.M (pinRates P bg p) i Z s)
    (rgt : Check L p.M (pinRates Q bg p) i Z s)
    (cl : ∀ e r, s = Move.ordinary e r → Agree L r)
    (cnt : (s.edges.card:ℝ) ≤ g) (mem : s.edges ⊆ edges H.coe)
    (dz : Disjoint (edges p.M) Z) (dis : Disjoint s.edges (edges p.M ∪ Z))
    (old : Ordered T H.verts L (edges p.M ∪ Z) (start (pinA bg p.i i) P.N) X) :
    Ordered T H.verts L (s.edges ∪ (edges p.M ∪ Z)) (finish (pinB bg p.i i) P.N) (δ+X) := by
  cases s with
  | weak e =>
    have h := embedded (mem (show e ∈ (Move.weak e).edges from Finset.mem_singleton_self _))
    apply one (e:=e) old fit dis budget.low
    intro _ _ _ _ y
    unfold cheap
    rw [show (4:ℝ)*2 = 8 by norm_num]
    exact Twin.weak y h ((est.deleted i hi _).1 lft rgt)
  | ordinary e r =>
    have h := embedded (mem (show e ∈ (Move.ordinary e r).edges from Finset.mem_singleton_self _))
    have z := physical_guard (lft.2 (cl _ _ rfl))
    have c : Twin.Calm L T.ha (T.base (edges p.M ∪ Z)) e :=
      fun _ _ q => z.silent o fit dz old.reg q
    apply one (e:=e) old fit dis budget.ord
    intro v hv ok y b
    exact Twin.ordinary (est.deleted i hi) h lft.1 rgt.1 c (T.base_dynamic _) old.1 fit old.reg
      (by rw [abs_of_nonneg hv.1]; exact hv.2) ok b
  | group E =>
    apply place (E:=E) old fit dis (budget.sync (E.card:ℝ) (by positivity) cnt)
    intro v _ ok y z
    exact batch_bill (est.chord i hi) ac wf w lft rgt fit ok ((T.base_dynamic _).stage _ _) z

end
end NewtonI.Coordinates
