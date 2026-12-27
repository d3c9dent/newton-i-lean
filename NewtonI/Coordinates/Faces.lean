import NewtonI.Coordinates.Compare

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

open SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
variable {bg : Background} {err C₀ : ℝ} {h : 0 < err} {ch : FixedChoice bg err h}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
variable {b : CoulombR3.Section2.Particles.State A.n} {D : Set (Phases H.verts)}
  {L : Layout H.verts} {x y : Phases H.verts}

def InvertibleOn {n : ℕ} {V : Set (Fin n)} (f : Phases V → Phases V) (D : Set (Phases V)) :=
  InjOn f D ∧ ∀ x ∈ D, ContDiffAt ℝ ∞ f x ∧ 1/2 ≤ |(fderiv ℝ f x).det|

def face (b : CoulombR3.Section2.Particles.State A.n) (H : Full A.n)
    (f : Trial A → Prop) : Set (Phases H.verts) :=
  {x | ∃ P : Trial A, f P ∧ P.P.x = fill b x}

lemma change_coeff {a : ℝ} {x y z w : CoulombR3.Section2.Particles.State A.n}
    {hn : 0 < (A.n:ℝ)} {hx : x ∈ domain a} {hy : y ∈ domain a}
    {hz : z ∈ domain a} {hw : w ∈ domain a} (f : x = z) (g : y = w) :
    coeff a hn hx hy = coeff a hn hz hw := by subst z w; rfl

lemma Align {f : Trial A → Prop}
    (good : ∀ P Q : Trial A, f P → f Q → (∀ i ∉ H.verts, P.P.x i = Q.P.x i) →
      L.Fits (P.commonTime Q) ∧ 1/2 ≤ |(L.matrix (twin P Q).ha (twin P Q).whole).det|) :
    InvertibleOn (measure L b) (face b H f) := by
  rcases (face b H f).eq_empty_or_nonempty with e|⟨z,x⟩
  · simp [e,InvertibleOn]
  obtain ⟨P₀,_,_⟩ := x
  apply linear_reduction L P₀.nn
  intro x hx y hy
  obtain ⟨P,a,r⟩ := hx
  obtain ⟨Q,c,s⟩ := hy
  have ext : ∀ i ∉ H.verts, P.P.x i = Q.P.x i := by
    intro i hi
    rw [r,s,fill_out _ _ hi,fill_out _ _ hi]
  obtain ⟨fit,det⟩ := good P Q a c ext
  have p : fill b x ∈ domain (P.commonTime Q) := r ▸ (twin P Q).left
  have q : fill b y ∈ domain (P.commonTime Q) := s ▸ (twin P Q).right
  refine ⟨P.commonTime Q,(twin P Q).ha,p,q,fit,?_⟩
  unfold Twin.whole at det
  rw [change_coeff (hz:=p) (hw:=q) r s] at det
  exact det

/-- Only fixed labels are compared. Neither the prefix endpoint nor any
other choice of a witness appears in the measurement function. -/
def cellLabel (P : Trial A) (e : PairId A.n) : Option Cover.Key :=
  if P.P.tiny (P.label e) then some (A.key (P.seed (P.label e))) else none

lemma joint_of_label {e : PairId A.n} (z : cellLabel P e = cellLabel Q e) :
    P.JointCompatible Q e := by
  unfold cellLabel at z
  split at z <;> split at z
  · exact .inr ⟨by assumption,by assumption,Option.some.inj z⟩
  · contradiction
  · contradiction
  exact .inl ⟨by assumption,by assumption⟩

structure FixedLabels (p : PinLedger.Plan H) where
  angular : Finset (Sym2 H.verts)
  keys : Sym2 H.verts → Option Cover.Key

def Records (P : Trial A) (bg : Background) (p : PinLedger.Plan H) (v : FixedLabels p) :=
  (∀ e ∈ remaining p, P.G.angle (pinParam bg p.i) (edgeOf P H e) ↔ e ∈ v.angular) ∧
    ∀ e ∈ p.M.edgeSet, cellLabel P (embedEdge H e) = v.keys e

lemma recorded_agree {v : FixedLabels p} (x : Records P bg p v) (y : Records Q bg p v) :
    Cells P Q p ∧ SameAngles P Q bg p (remaining p) :=
  ⟨fun i j h => joint_of_label (e:=embedEdge H s(i,j))
    ((x.2 _ h).trans (y.2 _ h).symm), fun e m => (x.1 e m).trans (y.1 e m).symm⟩

theorem p_coordinates_ordinary (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (b : CoulombR3.Section2.Particles.State A.n) (p : PinLedger.Plan H)
    (l : List (Replay.Move H.verts)) (u : PairId A.n → ℝ) (t₀ : H.verts → ℝ) (v : FixedLabels p) :
    InvertibleOn (measure (gaugeAt p l u t₀) b)
      (face b H fun P => Ready P ch Mp C₀ p l u t₀ ∧ Records P bg p v) := by
  apply Align
  rintro P Q ⟨a,x⟩ ⟨c,y⟩ ext
  obtain ⟨e,g⟩ := recorded_agree x y
  exact ⟨a.fits c,compare_selected a c s m ext e g⟩

end
end NewtonI.Coordinates

