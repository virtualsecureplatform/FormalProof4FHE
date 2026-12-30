import FormalProof4FHE.LWE.GSWOneCircularFiniteBlockSecurity

/-! # The public encryption circuit in the GSW challenge -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PublicChallenge
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWAccumulator GSWMasking GSWPublicKey
open GSWQuadraticPreimageGSW (StoredAdversary)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Finset

/-! ## Precomputing both possible public challenge ciphertexts -/

abbrev levels (k : ℕ) := (native k).levels

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "S" => StoredParity.Circuit.wires k
local notation "view" => StoredParity.Circuit.View k
local notation "R" => ZMod (modulus k)
local notation "Pos" => Bool × Fin (dimension k+1) × Fin ((dimension k+1) * (levels k))
local notation "Tape" => Coins (publicSamples k) ((dimension k+1) * (levels k))
local notation "Attack" => StoredAdversary (native k) (dimension k) (publicSamples k)
local notation "Input" => StoredParity.Circuit.View k × (Bool → StoredCiphertext (native k) (dimension k+1))
local notation "Arith" => Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires
variable (χ : ProbComp (ZMod (modulus k)))

/-- This input is used to count gates after fixing the independent
selector tape. The adversary receives only its selected ciphertext. -/
def candidates (t : Tape) (X : view) : Input :=
  (X,fun bit ↦ ciphertextFromCore g (hashCore (tableOfPublicKey X.1) t) bit)

def post (A : Attack) (Y : Input) : ProbComp Bool := do
  let bit ← $ᵗ Bool
  let messages ← A.chooseMessages Y.1
  let guess ← A.distinguish messages.2.2 (Y.2 (if bit then messages.1 else messages.2.1))
  pure (bit == guess)

theorem law (A : Attack) (X : view) :
    evalDist (challenge g N pub A X) =
      evalDist (do let t ← $ᵗ Tape; post k A (candidates k t X)) := by
  simp only [challenge,GSWMasking.game,maskingView,LawfulMonad.pure_bind,GSWMasking.encrypt,
    map_eq_bind_pure_comp,Function.comp_def,bind_assoc,storeTable_tableOfPublicKey,
    post,candidates]
  conv_rhs => rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun bit ↦ ?_
  conv_rhs => rw [evalDist_bind_bind_swap]
  simp only [← encryptStored_eq_ciphertextFromCore,storeTable_tableOfPublicKey]

def entry (i : Pos) (Y : Input) : R :=
  ciphertextView g (Y.2 i.1) i.2.1 i.2.2

def inputs : Signals (Input) :=
  pull Prod.fst S ∪ {f | ∃ i, f ∈ Arith W (entry k i)}

/-- The budget covers the adversary's choices, the selection of its
challenge and the comparison with its guess. Public encryption is
accounted for separately at the ordinary LWE endpoint. -/
def Fits (A : Attack) (b : ℕ) := Mixture (inputs k) (post k A) b

end

/-! ## Charging the subset sum and gadget offset for one output word -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "q" => modulus k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "S" => StoredParity.Circuit.wires k
local notation "view" => StoredParity.Circuit.View k
local notation "R" => ZMod (modulus k)
local notation "Row" => Fin (dimension k+1)
local notation "PCol" => Fin (publicSamples k)
local notation "Col" => Fin ((dimension k+1) * (levels k))
local notation "Pos" => Bool × Fin (dimension k+1) × Fin ((dimension k+1) * (levels k))
local notation "Tape" => Coins (publicSamples k) ((dimension k+1) * (levels k))
variable (χ : ProbComp (ZMod (modulus k)))

open GSWGadget TFHE.Gadget.Base

theorem table_input (j : PCol) (i : Row) :
    Has S W (fun X ↦ tableOfPublicKey X.1 j i) 0 := by
  apply Builds.wires
  rintro _ ⟨l,rfl⟩
  cases i using Fin.cases with
  | zero =>
    refine ⟨_,⟨(none,publicColumn g j,l),rfl⟩,?_⟩
    funext X
    simp [bit,publicColumn,readView,maskingView]
  | succ i =>
    refine ⟨_,⟨(some i,publicColumn g j,l),rfl⟩,?_⟩
    funext X
    simp [bit,publicColumn,readView,maskingView]

theorem core (t : Tape) (i : Row) (c : Col) :
    Has S W (fun X ↦ hashCore (tableOfPublicKey X.1) t c i) (pub * adder W) := by
  let v (j : PCol) (X : view) : R := if t c j then tableOfPublicKey X.1 j i else 0
  have hv (j : PCol) : Has S W (v j) 0 := by
    by_cases h : t c j
    · simpa only [v,h,ite_true] using table_input k j i
    simpa [v,h] using
      (constant («S» := S) (w := W) (0 : R))
  have hq : q = 2^W := by unfold modulus; rfl
  have hh := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq v hv univ
  simp only [card_univ,Fintype.card_fin,zero_add] at hh
  have he (X : view) : hashCore (tableOfPublicKey X.1) t c i = ∑ j, v j X := by
    simp only [hashCore,subsetHash,LeftoverHash.binarySubsetSum,Finset.sum_apply]
    exact sum_congr rfl fun j _ ↦ by cases h : t c j <;> simp [h,v]
  simp only [he]
  exact hh

theorem word_cost (t : Tape) (i : Pos) :
    Has S W (entry k i ∘ candidates k t) ((pub+1) * adder W) := by
  have hq : q = 2^W := by unfold modulus; rfl
  let z : R := ((bitMessage i.1:R) • gadget g (N+1)) i.2.1 i.2.2
  have hh := plus hq (core k t i.2.1 i.2.2) (constant z)
  simp only [Nat.add_zero,← Nat.succ_mul pub] at hh
  simpa only [Function.comp_def,entry,candidates,ciphertextFromCore,ciphertextView_storeCiphertext,
    Matrix.add_apply,Matrix.of_apply,z] using hh

end

/-! ## Sharing all bits of a prepared ciphertext word -/

section

/-- Charge each group of outputs once, even when several of its bits
are subsequently read. -/
theorem parallel {X I : Type} [Fintype I] {S : Signals X} {a : ℕ}
    (V : I → Signals X) (hv : ∀ i, Builds S (V i) a) :
    Builds S {f | ∃ i, f ∈ V i} (Fintype.card I * a) := by
  classical
  suffices h : ∀ t : Finset I, Builds S {f | ∃ i ∈ t, f ∈ V i} (t.card * a) by
    simpa using h univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    rw [card_empty,zero_mul]
    exact .wires (by simp)
  | @insert i t hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul]
    have he : {f | ∃ j ∈ insert i t, f ∈ V j} =
        {f | ∃ j ∈ t, f ∈ V j} ∪ V i := by
      ext
      simp [or_and_right,exists_or,or_comm]
    rw [he]
    exact ih.parallel (hv i)

end

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "pub" => publicSamples k
local notation "S" => StoredParity.Circuit.wires k
local notation "Pos" => Bool × Fin (dimension k+1) × Fin ((dimension k+1) * (levels k))
local notation "Tape" => Coins (publicSamples k) ((dimension k+1) * (levels k))
local notation "Input" => StoredParity.Circuit.View k × (Bool → StoredCiphertext (native k) (dimension k+1))
local notation "Arith" => Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires
variable (χ : ProbComp (ZMod (modulus k)))

def extra := 2 * ((N+1) * ((N+1)*W)) * ((pub+1) * adder W)

theorem prepare_all (t : Tape) :
    Builds S (pull (candidates k t) (inputs k)) (extra k) := by
  let V (i : Pos) := Arith W (entry k i ∘ candidates k t)
  have h : Builds S {f | ∃ i, f ∈ V i} (extra k) := by
    have hc : Fintype.card (Pos) = 2 * ((N+1) * ((N+1)*W)) := by
      simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
      rfl
    have hh := parallel V (word_cost k t)
    rw [hc] at hh
    exact hh
  have hsub : pull (candidates k t) (inputs k) ⊆ S ∪ {f | ∃ i, f ∈ V i} := by
    rintro _ ⟨_,(⟨v,hv,rfl⟩|⟨i,l,rfl⟩),rfl⟩
    · exact Or.inl hv
    · exact Or.inr ⟨i,l,rfl⟩
  simpa only [zero_add,add_zero] using!
    ((Builds.wires (Set.Subset.refl S)).parallel h).series (Builds.wires hsub)

theorem composed (t : Tape) {b : ℕ} {f : Input → Bool} (hf : Builds (inputs k) {f} b) :
    Builds S {f ∘ candidates k t} (extra k + b) := by
  have hh := hf.subst (candidates k t)
  rw [show pull (candidates k t) {f} = {f ∘ candidates k t} from Set.image_singleton] at hh
  exact (prepare_all k t).series hh

end

end FormalProof4FHE.LWE.GSWOneCircular.PublicChallenge
