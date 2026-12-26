import FormalProof4FHE.LWE.GSWOneCircularRowRequestsAssignment

/-! # An injective scheduler for requests made after observing unordered rows -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowRequests
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open SecretCube (act Ready)
open RowTransport (Preserves Quiet Covers short failure)
open WordSwap (unequal)
open NativeWord (ones)

/-! ## Causal requests with intact public columns and full response vector -/

section

variable {n u l t m q : ℕ}
local notation "K" => Bits n
local notation "Perm" => Equiv.Perm (Fin n)
local notation "Trace" => Fin t ↪ Fin n
local notation "Raw" => BatchTranscript (ZMod q) n m

variable (c : Fin m → Bool)
local notation "Reader" => BatchTranscript (ZMod q) n m → (Fin t ↪ Fin n)

def turn (π : Perm) (X : Raw) : Raw :=
  (fun i j ↦ if c j then X.1 (π i) j else X.1 i j,X.2)

theorem turn_refl (X : Raw) : turn c (Equiv.refl _) X = X := by
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) rfl
  simp [turn]

theorem turn_twice (π τ : Perm) (X : Raw) :
    turn c π (turn c τ X) = turn c (π.trans τ) X := by
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) rfl
  cases h : c j <;> simp [turn,h]

theorem turn_inj (π : Perm) : Function.Injective (turn c π : Raw → Raw) := by
  intro X Y he
  have ht := congrArg (turn c π.symm) he
  simpa only [turn_twice,Equiv.symm_trans_self,turn_refl] using ht

theorem preserved (s : K) (π : Perm) (hπ : Same s π) (X : Raw) :
    offset s (turn c π X) = offset s X := by
  let ρ := fun j ↦ if c j then π else Equiv.refl _
  have hh : ∀ j i, s (ρ j i) = s i := by
    intro j i
    unfold ρ
    split
    · exact hπ i
    rfl
  have he : (turn c π X).1 = OrderRank.rows ρ X.1 := by
    refine Matrix.ext fun i j ↦ ?_
    change (if c j then X.1 (π i) j else X.1 i j) = X.1 (ρ j i) j
    cases hj : c j <;> simp [ρ,hj]
  rw [NativeParity.offset,he,OrderRank.phase ρ s s hh]
  rfl

def Related (X Y : Raw) := ∃ π : Perm, Y = turn c π X

theorem related (π τ : Perm) (X Y : Raw) (h : Related c X Y) :
    Related c (turn c π X) (turn c τ Y) := by
  obtain ⟨σ,rfl⟩ := h
  refine ⟨(τ.trans σ).trans π.symm,?_⟩
  rw [turn_twice,turn_twice]
  exact congrArg (fun e ↦ turn c e X) (Equiv.ext fun j ↦ (π.apply_symm_apply _).symm)

def Agree (a : Trace) (r : ℕ) (X Y : Raw) :=
  ∀ i : Fin t, i.val < r → X.1 (a i) = Y.1 (a i)

/-- The address of a new row may use the multiset of complete rows,
all fixed data and the answers to the earlier requests. -/
def Causal (a : Reader) :=
  ∀ (X Y : Raw), Related c X Y → ∀ i : Fin t, Agree (a X) i.val X Y → a X i = a Y i

theorem Causal.through {a : Reader} (h : Causal c a) (X Y : Raw) (hr : Related c X Y)
    (r : ℕ) (he : Agree (a X) r X Y) : Before (a X) (a Y) (r+1) := by
  intro i hi
  exact h X Y hr i (fun j hj ↦ he j (by omega))

end

/-! ## The successive row choices define an injective change of variables -/

section

variable {n u l t m q : ℕ}
local notation "Perm" => Equiv.Perm (Fin n)
local notation "Raw" => BatchTranscript (ZMod q) n m

variable (c : Fin m → Bool)

variable (s : Bits n) (L : Fin u × Fin 1 × Bool ↪ Fin n)
variable (a : BatchTranscript (ZMod q) n m → (Fin t ↪ Fin n))

noncomputable def state (X : Raw) : ℕ → Perm
  | 0 => Equiv.refl _
  | r+1 =>
    if h : r < t then
      let π := state X r
      step s L (a (turn c π X)) ⟨r,h⟩ π
    else state X r

noncomputable def result (X : Raw) (r : ℕ) := turn c (state c s L a X r) X

theorem state_step (X : Raw) (i : Fin t) :
    state c s L a X (i.val+1) =
      step s L (a (result c s L a X i.val)) i (state c s L a X i.val) := by
  rw [state,dite_eq_left i.isLt]
  rfl

theorem agree_step (X : Raw) (i : Fin t) :
    Agree (a (result c s L a X i.val)) i.val
      (result c s L a X i.val) (result c s L a X (i.val+1)) := by
  intro j hj
  funext b
  let π := state c s L a X i.val
  let v := a (result c s L a X i.val)
  have he := fixed s L v i π (h := j) hj
  change (if c b then X.1 (π (v j)) b else X.1 (v j) b) =
    if c b then X.1 (state c s L a X (i.val+1) (v j)) b else X.1 (v j) b
  rw [state_step,he]

theorem same_trace (h : Causal c a) (X : Raw) (i : Fin t) :
    Before (a (result c s L a X i.val)) (a (result c s L a X (i.val+1))) (i.val+1) := by
  apply Causal.through c h _ _ _ _ (agree_step c s L a X i)
  exact related c _ _ X X ⟨Equiv.refl _,(turn_refl c X).symm⟩

theorem realized (h : Causal c a) (X : Raw) (r : ℕ) (hr : r ≤ t) :
    state c s L a X r = assign s L (a (result c s L a X r)) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    let i : Fin t := ⟨r,hr⟩
    have hh := same_trace c s L a h X i
    rw [← assign_prefix s L _ _ _ hh,assign_succ,state_step c s L a X i,ih (by omega)]

noncomputable def schedule (X : Raw) := result c s L a X t

theorem schedule_eq (h : Causal c a) (X : Raw) :
    schedule c s L a X = turn c (assign s L (a (schedule c s L a X)) t) X :=
  congrArg (fun π ↦ turn c π X) (realized c s L a h X t le_rfl)

theorem schedule_preserves (h : Causal c a) : Preserves s (schedule c s L a) := by
  constructor
  · intro X Y he
    have hu := schedule_eq c s L a h X
    rw [he] at hu
    exact turn_inj c _ (hu.symm.trans (schedule_eq c s L a h Y))
  intro X
  rw [schedule_eq c s L a h X]
  exact preserved c s _ (assign_same s L _ _) X

end

/-! ## Exchanging reserved rows does not change a successful query record -/

section

variable {n u l t m q : ℕ}
local notation "Idx" => Fin n
local notation "Perm" => Equiv.Perm (Fin n)
local notation "Pool" => Fin l × Bool ↪ Fin n
local notation "Raw" => BatchTranscript (ZMod q) n m

variable (c : Fin m → Bool)

variable (s : Bits n) (L : Fin u × Fin 1 × Bool ↪ Fin n)
variable (a : BatchTranscript (ZMod q) n m → (Fin t ↪ Fin n))

theorem preserve_answer (X Y : Raw) (π ρ : Perm) (j : Idx)
    (hπ : π j = ρ j) (he : X.1 (π j) = Y.1 (π j))
    (hr : Related c X Y) : (turn c π X).1 j = (turn c ρ Y).1 j := by
  funext b
  change (if c b then X.1 (π j) b else X.1 j b) = if c b then Y.1 (ρ j) b else Y.1 j b
  cases hc : c b
  · obtain ⟨σ,rfl⟩ := hr
    simp [turn,hc]
  simp only [ite_true,← hπ,he]

theorem assigned (h : Causal c a) (hL : Paired s L)
    (X Y U V : Raw) (hr : Related c X Y)
    (he : ∀ j ∉ Set.range L, X.1 j = Y.1 j)
    (hu : U = turn c (assign s L (a U) t) X)
    (hv : V = turn c (assign s L (a V) t) Y)
    (P : Pool) (ha : Free (a U) P) (hP : u ≤ (ones (unequal P s)).card) :
    Agree (a U) t U V := by
  have hh : Related c U V := by
    rw [hu,hv]
    exact related c _ _ X Y hr
  suffices ∀ r, Agree (a U) r U V from this t
  intro r
  induction r with
  | zero => exact fun _ hi ↦ (Nat.not_lt_zero _ hi).elim
  | succ r ih =>
    intro i hi
    by_cases hj : i.val < r
    · exact ih i hj
    have hw : Before (a U) (a V) (i.val+1) := (Causal.through c h U V hh r ih).mono hi
    have ht := preserve_answer c X Y _ _ (a U i)
      (next_row s L (a U) (a V) i hw) (he _ (protected_row s L hL (a U) i P ha hP)) hr
    exact (congrArg (fun Z : Raw ↦ Z.1 (a U i)) hu).trans
      (ht.trans (congrArg (fun Z : Raw ↦ Z.1 (a U i)) hv).symm)

theorem unchanged (h : Causal c a) (hL : Paired s L)
    (X Y : Raw) (hr : Related c X Y)
    (he : ∀ j ∉ Set.range L, X.1 j = Y.1 j)
    (P : Pool) (ha : Free (a (schedule c s L a X)) P)
    (hP : u ≤ (ones (unequal P s)).card) :
    Related c (schedule c s L a X) (schedule c s L a Y) ∧
      Agree (a (schedule c s L a X)) t (schedule c s L a X) (schedule c s L a Y) :=
  ⟨related c _ _ X Y hr,assigned c s L a h hL X Y _ _ hr he
    (schedule_eq c s L a h X) (schedule_eq c s L a h Y) P ha hP⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.RowRequests
