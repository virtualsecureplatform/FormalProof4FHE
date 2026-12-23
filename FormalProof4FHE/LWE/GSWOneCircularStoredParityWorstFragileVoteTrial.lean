import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVotePanel

/-! # Restoring all internal products from one binary word -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

open Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "j₀" => Swap.first k

local notation "Idx" => Fin (prime k ^ 2)

local notation "D" => depth k
local notation "Out" => Bits (N - D)
variable (E : LayoutAt depth k)
local notation "joinE" => Restriction.join E Bool

local notation "read" => unpack g PP
local notation "W" => width k
local notation "Pair" => Triangle.Index (depth k)
local notation "Z" => Orbit.Pivots (modulus k) (depth k)
local notation "spread" => Orbit.spread E g PP
local notation "extract" => Orbit.extract E g PP (Orbit.levels k)

def plant (t : Bits D) (v : View k) : View k :=
  save (read v + (0,spread (Triangle.signal 0 t)))

theorem plant_matrix (t : Bits D) (v : View k) :
    SignedSIS.matrix k (plant k E t v) = SignedSIS.matrix k v := by
  refine congrArg (SignedSIS.augment k) (table_match k _ _ ?_ ?_)
  · simp [plant,unpack,readView_storeTranscript]
  intro j
  have hz : spread (Triangle.signal 0 t) (TopBit.row k j) = 0 := by
    rw [TopBit.row,Orbit.spread,Fin.addCases_left]
  simp only [plant,unpack,readView_storeTranscript,Prod.snd_add]
  exact (congrArg (fun z ↦ (read v).2 (TopBit.row k j) + z) hz).trans (add_zero _)

theorem plant_reads (t : Bits D) (u : Reader k) {B : Polynomial ℕ}
    (hu : Reads k u (B.eval k)) : Reads k (u ∘ plant k E t) ((queryPoly B).eval k) := by
  intro i
  rw [IntervalCover.Circuit.Gates.Decode.query_eval]
  exact (Correction.translate g PP (show modulus k = 2^W by unfold modulus; rfl)
    _ (hu i) (0,spread (Triangle.signal 0 t))).budget (Nat.le_succ _)

variable (i : Fin (prime k ^ 2))

def trial (v : View k) (s : Secret k) (t : Bits D) : View k :=
  plant k (grid k i) t (corrected k v s (Swap.fallback k) i)

theorem trial_matrix (v : View k) (s : Secret k) (t : Bits D) :
    SignedSIS.matrix k (trial k i v s t) = SignedSIS.matrix k v := by
  rw [trial,plant_matrix,matrix_fixed]

theorem trial_true (X : Batch k) (s : Secret k) :
    trial k i (save X) s (hiddenBits k (grid k i) s) = save X := by
  simp only [trial,plant,corrected,unpack,readView_storeTranscript,revise,zero_residual,
    Prod.mk_add_mk,add_zero,sub_add_cancel]

theorem trial_digits (v : View k) (s : Secret k) (t : Bits D) (u : Pair) :
    let x := (read (corrected k v s (Swap.fallback k) i)).2
    let y := (read (trial k i v s t)).2
    let pick := Orbit.extract (grid k i) g PP (Orbit.levels k)
    pick y u = pick x u ∨ pick y u = pick x u - 1 := by
  let L := grid k i
  have he := congrFun (Orbit.section_eq L g PP (Orbit.levels k)
    (Triangle.signal 0 t)) u
  simp only [trial,plant,unpack,readView_storeTranscript,Prod.snd_add]
  unfold Orbit.extract at he ⊢
  simp only [Pi.add_apply]
  unfold L at he
  rw [he]
  unfold Triangle.signal
  split <;> simp [sub_eq_add_neg]

variable (G : SignedSIS.Solver k) (ι : Fin k ↪ Fin (depth k))

def readBlock (v : View k) : Bits k := fun l ↦ signedPrefix k G v (grid k i (.inl (ι l)))

def trials : Panel k (Bits D) :=
  ⟨i,fun _ ↦ Swap.fallback k,fun _ s l ↦ s (ι l),
    fun _ t ↦ readBlock k i G ι ∘ plant k (grid k i) t⟩

theorem trials_affordable {B : Polynomial ℕ} (hg : Fits k (signedPrefix k G) (B.eval k)) :
    affordable k (trials k i G ι) ((queryPoly B).eval k) := by
  intro b
  refine ⟨select_balanced ι,?_⟩
  intro t
  exact plant_reads k (grid k i) t (readBlock k i G ι) (B := B)
    (fun l ↦ hg (grid k i (.inl (ι l))))

def stableTrials (p : ℕ) (v : View k) : Prop :=
  SignedSIS.Solves k v (G v) ∧
    biasedWord k p (readBlock k i G ι v)
      (fun t ↦ readBlock k i G ι (trial k i v (signedPrefix k G v) t))

theorem stable_hit (p : ℕ) (v : View k) (h : stableTrials k i G ι p v) :
    weakHit k p (trials k i G ι) v := ⟨G v,h.1,h.2⟩

theorem stable_trials_secure (hl : Hard depth) (p : ℕ) (B : Polynomial ℕ)
    (L : ∀ j, Fin (prime j ^ 2)) (F : ∀ j, SignedSIS.Solver j)
    (J : ∀ j, Fin j ↪ Fin (depth j))
    (hf : ∀ j, Fits j (signedPrefix j (F j)) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j
      (stableTrials j (L j) (F j) (J j) p))) := by
  refine negligible_of_le ?_ (weak_secure hl p (queryPoly B)
    (fun j ↦ trials j (L j) (F j) (J j)) (fun j ↦ trials_affordable j _ _ _ (hf j)))
  exact fun j ↦ ENNReal.ofReal_le_ofReal (planted_mono j (stable_hit j _ _ _ _))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
