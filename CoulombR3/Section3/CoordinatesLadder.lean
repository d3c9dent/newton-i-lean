import CoulombR3.Section3.CoordinatesSizes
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


open SimpleGraph Sync Reduction.Blocks PinMoment Replay
variable {P Q : GroupSystem n} {T : Twin P Q} {B : ExtendedBackground} {U : Pins.Calibration}
  {p p₁ : LocalTestParams} {A M v w b Y X δ σ : ℝ} {H : Full n}
  {D : Path (duration P Q) (Op (State n))} {k i j : ℕ} {S : Set (Sym2 (Fin n))} {t : Pins.Times n}
  {L : Layout H.verts} {F R : SimpleGraph H.verts} {d : H.verts → ℕ}
  {e : Sym2 H.verts} {E J Z : Finset (Sym2 H.verts)} {l : List (Move H.verts)}
  {a₀ b₀ : ℕ → ℝ}

variable {g h : ℝ} {z : ℕ} {W : CoordPowers z}

structure Ladder (T : Twin P Q) (L : Layout H.verts) (R F : SimpleGraph H.verts)
    (B : ExtendedBackground) (U : Pins.Calibration) (p₁ p : LocalTestParams) (A M v : ℝ)
    (k : ℕ) (S : Set (Sym2 (Fin n))) (t : Pins.Times n)
    (W : CoordPowers z) (a₀ b₀ : ℕ → ℝ) (g δ : ℝ) : Prop where
  lo : ∀ i : Fin z, W.a i = a₀ i
  hi : ∀ i : Fin z, W.b i = b₀ i
  bands : Bands W p A (p₁.chi/5) g n δ
  estimates : ∀ i < z, Measured B U p₁ p A M v (a₀ i) (b₀ i) H T.size T.l.one T.r.one k S t
  wire : Wires T v H F R L t
  rooted : ∃ d, L.Rooted R d
  fit : L.Fits (duration P Q)

variable (u : Ladder T L R F B U p₁ p A M v k S t W a₀ b₀ g δ)
include u

lemma Ladder.start_at (hi : i < z) (h2 : h ≤ 2)
    (old : Ordered T H.verts L J (h * cap W (i+1) n) X) :
    Ordered T H.verts L J (start (a₀ i) n) X := by
  have a := u.bands.next i hi
  rw [u.lo] at a
  exact old.mono ((mul_le_mul_of_nonneg_right h2 (u.bands.cap_nn _)).trans a) le_rfl

lemma Ladder.finish_at (hi : i < z) (h1 : 1 ≤ h)
    (old : Ordered T H.verts L J (finish (b₀ i) n) X) :
    Ordered T H.verts L J (h * cap W i n) X := by
  apply old.mono _ le_rfl
  apply le_trans _ (le_mul_of_one_le_left (u.bands.cap_nn _) h1)
  rw [cap,level,dite_eq_left hi,u.hi]; exact le_rfl

lemma Ladder.room (hi : i < z) :
    Slot A (a₀ i) (b₀ i) (p₁.chi/5) g n δ := by
  have f := u.bands.atSlot ⟨i,hi⟩
  rwa [u.lo,u.hi] at f

theorem Ladder.reinsert
    (lft : Book L R (rates B A a₀ b₀ H F T.size T.l.one k) Z i l j)
    (rgt : Book L R (rates B A a₀ b₀ H F T.size T.r.one k) Z i l j)
    (bound : j ≤ z) (cl : Anchored L l) (tm : Timed H F l S)
    (mem : covered l ⊆ edges H.coe) (cnt : ((covered l).card:ℝ) ≤ g)
    (dis : Disjoint (edges R) (covered l ∪ Z))
    (h1 : 1 ≤ h) (h2 : h ≤ 2)
    (old : Ordered T H.verts L (edges R ∪ Z) (h * cap W j n) X) :
    Ordered T H.verts L (edges R ∪ (covered l ∪ Z))
      (h * cap W i n) (l.length*δ+X) := by
  induction lft with
  | nil => simpa using old
  | @cons i j s l e dd a ih =>
    cases rgt with
    | cons e' _ a' =>
      have q := a.length
      have hi : i < z := by omega
      rw [covered_cons,Finset.union_assoc,Finset.disjoint_union_right] at dis
      rw [covered_cons] at mem cnt
      have c : (s.edges.card:ℝ) ≤ g :=
        (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left)).trans cnt
      have c' : ((covered l).card:ℝ) ≤ g :=
        (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_right)).trans cnt
      have b' := ih a' bound cl.tail (fun _ h => tm _ (List.mem_cons_of_mem _ h))
        (Finset.subset_union_right.trans mem) c' dis.2 old
      obtain ⟨d,o⟩ := u.rooted
      have r := place_move (u.estimates i hi) u.wire o u.fit (u.room hi) e e'
        (by rintro _ _ rfl; exact cl _ _ (List.mem_cons_self ..))
        (by rintro _ rfl; exact tm _ (List.mem_cons_self ..)) c (Finset.subset_union_left.trans mem)
        dis.2 (Finset.disjoint_union_right.mpr ⟨dis.1.symm,dd⟩) (u.start_at hi h2 b')
      rw [covered_cons,Finset.union_assoc,Finset.union_left_comm (edges R) s.edges,
        List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ δ,add_assoc δ]
      exact u.finish_at hi h1 r

end
end CoulombR3.Section3.Coordinates
