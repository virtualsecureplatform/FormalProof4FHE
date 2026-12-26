import FormalProof4FHE.LWE.GSWOneCircularMaskOrbitSecurity

/-! # Sharing the whole batch except the order of the upper rows -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskOrbit
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open Parity (combine flipBy walsh)
open LeftoverHash (binarySubsetSum)
open PermutationSpan (moves Code code_card orbit rankMean)
open NativeBias (correlated independentMean)
open WalshBand (contrast)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeDisclosure (restored)
open ProjectionCells (response)
open OrientationBudget (rounds ratio)
open NativeWindow (prepare sample post_score)
open HelperEntropy (padding exchange)
open NativeBias (coins pay takeRows)
open ProjectionSize (payoff simulate low)
open FormalProof4FHE.BlockBinary

/-! ## The overhead for one block is a vanishing fraction of the secret length -/

section

variable (k : ℕ) (d : ℕ → ℕ) {l : ℕ}
local notation "N" => dimension k
local notation "g" => ProjectionSize.length d k

open NativeBias (shortMask body)
open HelperEntropy (modulus_split)

open StoredParity.Circuit.Correction.Worst.Padding (dim_formula)

def single (n : ℕ) : Fin n → Fin 1 := fun _ ↦ 0

theorem all_moves {n : ℕ} (e : Equiv.Perm (Fin n)) : e ∈ moves (single n) := fun _ ↦ rfl

theorem single_count (n : ℕ) : Fintype.card (Code (single n)) = (n+1)^4 := by
  rw [code_card]
  have ht (j : Fin 1) : PermutationSpan.sizeAt (single n) j = n := by
    let e : {i // single n i = j} ≃ Fin n :=
      ⟨Subtype.val,fun i ↦ ⟨i,Subsingleton.elim _ _⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
    exact (Fintype.card_congr e).trans (Fintype.card_fin _)
  simp [ht]

def overhead (D : ℕ → ℕ) (i : ℕ) := ProjectionSize.length D i + 2*i +
  4*(Nat.log 2 (dimension i+1)+1)

def allowance (D : ℕ → ℕ) (i : ℕ) := dimension i - overhead D i

theorem count_le (n : ℕ) : Fintype.card (Code (single n)) ≤ 2^(4*(Nat.log 2 (n+1)+1)) := by
  rw [single_count,mul_comm 4,pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) _).le _

theorem fit (hc : overhead d k ≤ N) :
    Fintype.card (Code (single N)) * 2^(allowance d k) * 2^(g+2*k) ≤ 2^N := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (count_le N))).trans ?_
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold allowance overhead at *
  omega

theorem log_bound : Nat.log 2 (N+1)+1 ≤ 2 + 5*(k+1) := by
  have hp : k+1 ≤ 2^(k+1) := Nat.lt_two_pow_self.le
  apply Nat.log_lt_of_lt_pow (by omega)
  rw [pow_add,mul_comm 5,pow_mul,dim_formula]
  have ht : 0 < (k+1)^5 := by positivity
  have hu := Nat.pow_le_pow_left hp 5
  omega

theorem vanishing (hd : ∀ i, d i ≤ dimension i) (a : ℕ) :
    ∀ᶠ i in atTop, a * overhead d i ≤ dimension i := by
  filter_upwards [NativeHints.room (a*32)] with i hi
  have he : ProjectionSize.length d i + i + 1 ≤ NativeHints.reserve i := by
    unfold ProjectionSize.length NativeHints.reserve
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hd _)) _) _
  have hh : overhead d i ≤ 32 * NativeHints.reserve i := by
    unfold overhead
    have ht := log_bound i
    omega
  rw [dim_formula]
  exact (Nat.mul_le_mul_left a hh).trans ((le_of_eq (mul_assoc a 32 _).symm).trans
    (hi.trans (Nat.le_mul_of_pos_left _ (show 0 < 2 by decide))))

end

/-! ## Protocols with private row order and private orientation -/

section

variable (k : ℕ) (d : ℕ → ℕ) {l : ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "V" => ZMod (modulus (atRoot k))
local notation "Q" => ZMod (modulus k)
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "High" => Matrix (Fin N) (Fin M) V
local notation "Body" => Fin M → Q

open NativeBias (shortMask body)
open HelperEntropy (modulus_split)

def Simple (F : Family) :=
  ∀ (b : Ks) (c : Low) (B : High) (y : Body),
    (matrix k (single N) F b c B y).rank ≤ 2^(allowance d k)

def Communicates (F : Family) :=
  ∀ (b : Ks) (c : Low) (B : High) (y : Body),
    ∃ a ≤ 2^(allowance d k), Mask.Protocol a (matrix k (single N) F b c B y)

theorem simple (F : Family) (h : Communicates k d F) : Simple k d F := by
  intro b c B y
  obtain ⟨a,ha,hp⟩ := h b c B y
  exact (NativeProtocol.protocol_rank hp).trans ha

theorem local_of_simple (hc : overhead d k ≤ N) (F : Family) (hs : Simple k d F) :
    Local k d F := by
  intro b c
  refine ⟨1,single N,?_⟩
  intro B y
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hs b c B y))).trans (fit k d hc)

theorem single_block (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (f : ∀ i, ViewObserver i) (hf : Small f P)
    (hs : ∀ᶠ i in atTop, Simple i d (restored i (f i))) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply original d hd hl P f hf
  filter_upwards [hs,vanishing d hd 1] with i ht hi
  rw [one_mul] at hi
  exact local_of_simple i d hi _ ht

/-- For each fixed batch only the order of the upper mask rows and
the orientation string are private inputs to the protocol. -/
theorem protocols (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (f : ∀ i, ViewObserver i) (hf : Small f P)
    (hs : ∀ᶠ i in atTop, Communicates i d (restored i (f i))) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply single_block d hd hl P f hf
  filter_upwards [hs] with i ht
  exact simple i d _ ht

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskOrbit
