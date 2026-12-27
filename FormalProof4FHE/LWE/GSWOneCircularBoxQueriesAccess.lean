import FormalProof4FHE.LWE.GSWOneCircularBoxReportsPrograms
import FormalProof4FHE.LWE.GSWOneCircularAdaptiveQuestionsSecurity

/-! # Transferring rectangular reports to the stored GSW game -/

open Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BoxQueries
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot)
open NativeDisclosure (restored)
open NativeWindow (Shared Clean)
open ProjectionSize (Enough covers)
open AdaptiveCoding (response Ready halfOrder leave)
open Operational (Reusable)
open BoxReports (Strategies Layout)

/-! ## From rectangular partitions to the original stored key -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
local notation "Poly" => Polynomial ℕ
local notation "size" => ProjectionSize.length d k

local notation "A" => AdaptiveCoding.price k
local notation "gap" D:arg => negligible (fun i ↦ ENNReal.ofReal
  (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i)))

/-- A different decomposition is allowed at every normalized key.
Only the menu of encodings is fixed by the responses and low mask bits. -/
def Access (w v z : ℕ) (F : ViewObserver k) :=
  ∀ X : Obs, Clean k X → ∃ (I : Type) (_ : Fintype I)
    (E : I → (Ks) ↪ (Fin N → Fin (2^w))), Fintype.card I ≤ 2^z ∧
    ∀ Y, Clean k Y → Shared k allBits Y X →
      Strategies E v (response k (restored k F) Y)

/-- Each question is an arbitrary predicate on any one word of the
selected encoding. Its choice may depend on all the previous answers. -/
def Reads (w v z : ℕ) (F : ViewObserver k) :=
  ∀ X : Obs, Clean k X → ∃ (I : Type) (_ : Fintype I) (E : I → Layout N w),
    Fintype.card I ≤ 2^z ∧ ∀ Y, Clean k Y → Shared k allBits Y X →
      ∃ i, BoxReports.Tree (E i).pack v (response k (restored k F) Y)

theorem access {w v z : ℕ} {F : ViewObserver k} (hf : Reads k w v z F) :
    Access k w v z F := by
  intro X hx
  obtain ⟨I,hI,E,hc,he⟩ := hf X hx
  refine ⟨I,hI,fun i ↦ (E i).pack,hc,fun Y hy hs ↦ ?_⟩
  obtain ⟨i,hi⟩ := he Y hy hs
  have hn : 0 < N := by rw [dim_formula]; positivity
  exact BoxReports.pure (BoxReports.Tree.boxes (fun i ↦ (E i).pack) i hn (E i).product hi)

theorem ready {w v z b u c a r : ℕ} {F : ViewObserver k}
    (hf : Access k w v z F)
    (ht : 0 < r) (hr : (16*2^(a+10))^2 ≤ 2^r)
    (hc : 2^z * ((dimension k).choose u * 2^(2*w*u)) + 1 ≤ 2^b)
    (hv : v+w*u+u ≤ N) (h₁ : size+(N-u+1)+c+(k+1) ≤ N)
    (h₂ : b + 2^r*(2*size+(k+1)) ≤ a*c) :
    Ready k d r (restored k F) := by
  intro Y hy hs t f _
  obtain ⟨I,hI,E,he,htree⟩ := hf _ (hy 0)
  exact BoxReports.pass ht hr (covers k d _) (ProjectionSize.card k d)
    ((Nat.add_le_add_right (Nat.mul_le_mul_right _ he) _).trans hc) hv h₁ h₂ E
    (fun T ↦ response k (restored k F) (Y T)) (fun T ↦ htree _ (hy T) (hs T))
    (fun x ↦ Parity.combine (f x) t)

theorem security (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Poly) (F : ∀ i, ViewObserver i) (hf : Small F P)
    (h : ∀ᶠ i in atTop, ∃ w v z b u c a r, Access i w v z (F i) ∧
      0 < r ∧ Enough i r ∧ (16*2^(a+10))^2 ≤ 2^r ∧
      2^z * ((dimension i).choose u * 2^(2*w*u)) + 1 ≤ 2^b ∧
      v+w*u+u ≤ dimension i ∧
      ProjectionSize.length d i+(dimension i-u+1)+c+(i+1) ≤ dimension i ∧
      b+2^r*(2*ProjectionSize.length d i+(i+1)) ≤ a*c) :
    Reusable fresh ∧ gap F := by
  refine ⟨Operational.native_correct,AdaptiveCoding.original d hd hl P F hf ?_⟩
  filter_upwards [h] with i hi
  obtain ⟨w,v,z,b,u,c,a,r,he,ht,hn,hr,hc,hv,h₁,h₂⟩ := hi
  exact ⟨_,hn,ready i d he ht hr hc hv h₁ h₂⟩

end

/-! ## Alphabet size, descriptions and the cost of rare classes -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "size" => ProjectionSize.length d k

local notation "R" => NativeMoment.reserve k
local notation "A" => AdaptiveCoding.price k
local notation "m" => 2^(2*halfOrder k)

def blockBits (i : ℕ) := AdaptiveCoding.price i / 4
def freeWords (i : ℕ) := 2^(2*blockBits i+2)*leave i
def classBits (i : ℕ) := (AdaptiveCoding.price i-1)*freeWords i + 1
def missing (i : ℕ) := (blockBits i+1)*freeWords i
def questions (i : ℕ) := dimension i - missing i

local notation "W" => blockBits k
local notation "U" => freeWords k
local notation "B" => classBits k

theorem count_words (ha : 4 ≤ A) (hn : leave k ≤ N) :
    2^U*((dimension k).choose U * 2^(2*W*U)) + 1 ≤ 2^B := by
  let t := A-(2*W+2)
  have ht : t+(2*W+2) = A := by unfold t blockBits; omega
  have hr : 6*N ≤ 2^t*U := by
    rw [freeWords,← mul_assoc (2^t),← pow_add,ht]
    exact AdaptiveCoding.room k hn
  have hc : (dimension k).choose U ≤ 2^(t*U) := by
    rw [pow_mul]
    have hg : (2:ℝ)^t / 2 ≤ 2^t := half_le_self (by positivity)
    exact_mod_cast (NativeMoment.choose_bound hr).trans (pow_le_pow_left₀ (by positivity) hg _)
  have he : U + (t*U + 2*W*U) = (A-1)*U := by
    rw [show A-1 = 1+(t+2*W) by omega,add_mul,one_mul,add_mul]
  have hd := Nat.mul_le_mul_left (2^U) (Nat.mul_le_mul_right (2^(2*W*U)) hc)
  rw [← pow_add,← pow_add,he] at hd
  rw [classBits,pow_succ,mul_two]
  exact Nat.add_le_add hd (by exact Nat.one_le_pow _ _ (by decide))

theorem free_lower : 4 * leave k ≤ U := by
  refine Nat.mul_le_mul_right _ ?_
  exact Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ 2*W+2 by omega)

theorem charge (hk : 1 ≤ k) (hd : d (atRoot k) ≤ dimension (atRoot k)) (ha : 4 ≤ A) :
    B + A*(size+k+2) + m*(2*size+(k+1)) ≤ A*U := by
  have ho := AdaptiveQuestions.overhead k d hk hd
  have hv : A*(size+k+2) ≤ 2*(A*(size+k+1)) := by
    rw [mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have hu := free_lower k
  have hp : 0 < R := Nat.lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have he : U ≤ A*U := Nat.le_mul_of_pos_left _ (by omega)
  unfold leave at hu
  rw [classBits,Nat.sub_mul,one_mul]
  omega

theorem allocate (hk : 1 ≤ k) (hd : d (atRoot k) ≤ dimension (atRoot k))
    (ha : 4 ≤ A) (hu : U ≤ N) :
    ∃ c, size+(N-U+1)+c+(k+1) ≤ N ∧ B + m*(2*size+(k+1)) ≤ A*c := by
  have hc := charge k d hk hd ha
  have hl : size+k+2 ≤ U := Nat.le_of_mul_le_mul_left (by omega : A*(size+k+2) ≤ A*U)
    (by omega)
  refine ⟨U-(size+k+2),by omega,?_⟩
  rw [Nat.mul_sub]
  omega

end

end FormalProof4FHE.LWE.GSWOneCircular.BoxQueries
