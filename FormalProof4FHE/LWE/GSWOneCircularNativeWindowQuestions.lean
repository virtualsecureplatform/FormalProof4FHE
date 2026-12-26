import FormalProof4FHE.LWE.GSWOneCircularNativeWindowSecurity

/-! # A linear question and an orientation reply of nearly full length -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeWindow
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
open NativeRows (chosen chosen_card put outside insertRows insert_outside publicMask)
open NativeBlock (Apart)
open NativeMoment (integrate_sign image_covers)
open NativeSparse (Random)
open NativeLevel (Fit)
open NativeCube (Enough)
open LeftoverHash (binarySubsetSum)

/-! ## Encoding a question and a reply with a final local computation -/

section

open NativeSparse (Tree)
variable {X Y : Type} {a b n h : ℕ}

theorem send_left (L : X → Bits n) (P : Bits n → X → Y → ℝ) (hp : ∀ z, Tree a b (P z)) :
    Tree a (b + n) (fun x y ↦ P (L x) x y) := by
  induction n with
  | zero =>
    have he (x : X) : L x = fun _ ↦ false := by funext i; exact Fin.elim0 i
    simp only [he,add_zero]
    exact hp _
  | succ n ih =>
    let Q := fun x ↦ Fin.tail (L x)
    have hh (c : Bool) := ih Q (fun z ↦ P (Fin.cons c z)) (fun _ ↦ hp _)
    rw [Nat.add_succ]
    convert NativeSparse.Tree.left (fun x ↦ L x 0) (hh true) (hh false) using 1
    funext x y
    have hx : P (L x) x y = P (Fin.cons (L x 0) (Q x)) x y := by
      rw [show Fin.cons (L x 0) (Q x) = L x from Fin.cons_self_tail _]
    rw [hx]
    cases L x 0 <;> rfl

theorem send_right (L : Y → Bits n) (P : Bits n → X → Y → ℝ) (hp : ∀ z, Tree a b (P z)) :
    Tree a (b + a * n) (fun x y ↦ P (L y) x y) := by
  induction n with
  | zero =>
    have he (y : Y) : L y = fun _ ↦ false := by funext i; exact Fin.elim0 i
    simp only [he,mul_zero,add_zero]
    exact hp _
  | succ n ih =>
    let Q := fun y ↦ Fin.tail (L y)
    have hh (c : Bool) := ih Q (fun z ↦ P (Fin.cons c z)) (fun _ ↦ hp _)
    rw [Nat.mul_succ,← add_assoc]
    convert NativeSparse.Tree.right (fun y ↦ L y 0) (hh true) (hh false) using 1
    funext x y
    have hx : P (L y) x y = P (Fin.cons (L y 0) (Q y)) x y := by
      rw [show Fin.cons (L y 0) (Q y) = L y from Fin.cons_self_tail _]
    rw [hx]
    cases L y 0 <;> rfl

theorem roundtrip (a : ℕ) (q : X → Bits h) (L : Bits h → Y → Bits n)
    (d : Bits h → Bits n → X → ℝ) (hd : ∀ i j x, |d i j x| ≤ 1) :
    Tree a (a*n+h) (fun x y ↦ d (q x) (L (q x) y) x) := by
  apply send_left q (fun i x y ↦ d i (L i y) x)
  intro i
  rw [← zero_add (a*n)]
  refine send_right (L i) (fun j x _ ↦ d i j x) (fun j ↦ ?_)
  simpa only [mul_one] using Tree.leaf (a := a) (b := 0) (d i j)
    (fun _ : Y ↦ 1) (hd i j) (fun _ ↦ by norm_num)

theorem randomized {F : X → Y → ℝ} (hf : Tree a b F) : Random a b F :=
  ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ F,fun _ ↦ by norm_num,by simp,fun _ ↦ hf,
    fun _ _ ↦ by simp⟩

end

/-! ## A linear question with a reply rate approaching one -/

section

variable (k : ℕ)
local notation "N" => dimension k

local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))

local notation "bits" => NativeAux.bits k

open NativeMoment (order)
open NativeSparse (price_grows)
open NativeRows (few_rows)
local notation "fee" => NativeSparse.price k
local notation "r₀" => 2*NativeMoment.order k

/-- The first message has c*n bits. -/
def reply (i c : ℕ) := (NativeSparse.price i - (c+2)) * dimension i / NativeSparse.price i

theorem reply_cost (c : ℕ) (hc : c+2 ≤ fee) (hu : NativeRows.rows k (order k) ≤ N) :
    Available k fee (r₀) (fee * reply k c + c*N) allBits := by
  rw [Available,Finset.card_univ,Fintype.card_fin]
  change fee * reply k c + c*N + N + NativeRows.rows k (order k) ≤ _
  calc
    _ ≤ (fee-(c+2))*N + c*N + N + N :=
      Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_div_le _ _) _) _) hu
    _ = _ := by
      rw [← add_mul,← Nat.succ_mul,← Nat.succ_mul]
      exact congrArg (· * N) (by omega)

theorem reply_le (c : ℕ) (hc : c+2 ≤ fee) : reply k c ≤ N := by
  unfold reply
  apply (Nat.div_le_iff_le_mul (by omega : 0 < fee)).mpr
  have he := Nat.mul_le_mul_right N (Nat.sub_le fee (c+2))
  rw [mul_comm fee N] at he
  omega

theorem full_rate (c t₀ : ℕ) : ∀ᶠ i in atTop,
    t₀ * (dimension i - reply i c) ≤ dimension i := by
  filter_upwards [price_grows (t₀*(c+3)),price_grows (c+2),smaller] with i ht hc hs
  have hm : NativeSparse.price i ≤ dimension i := by
    have hl := (Nat.lt_two_pow_self (n := order i)).le.trans (NativeMoment.order_upper i)
    rw [dim_formula]
    have hh := Nat.le_self_pow (by decide : 5 ≠ 0) (i+1)
    unfold NativeSparse.price
    omega
  have he : NativeSparse.price i * reply i c + (c+2)*dimension i +
      ((NativeSparse.price i - (c+2))*dimension i % NativeSparse.price i) =
        NativeSparse.price i * dimension i := by
    rw [reply,add_right_comm,Nat.div_add_mod,← add_mul,Nat.sub_add_cancel hc]
  have hf := Nat.mod_lt ((NativeSparse.price i - (c+2))*dimension i) (by omega : 0 < NativeSparse.price i)
  have hu := reply_le i c hc
  by_cases hz : t₀ = 0
  · simp [hz]
  apply le_of_mul_le_mul_left _ (by omega : 0 < c+3)
  rw [← mul_assoc,mul_comm (c+3)]
  refine (Nat.mul_le_mul_right _ ht).trans ?_
  rw [Nat.mul_sub,Nat.add_mul c 3]
  rw [Nat.add_mul c 2] at he
  omega

end

/-! ## Arbitrary questions about the orientations after seeing the normalized key -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))

local notation "Family" => Bits (dimension k) → ViewObserver k

local notation "Poly" => Polynomial ℕ

open NativeMoment (order)
open NativeSparse (price_grows)
open NativeRows (few_rows)
open NativeDisclosure (Families Safe Bounded restored)

def Questions (c : ℕ) (d : Family) :=
  ∀ X : Obs, Clean k X →
    ∃ (ask : Obs → Bits (c*N)) (answer : Bits (c*N) → Ks → Bits (reply k c))
      (decideAt : Bits (c*N) → Bits (reply k c) → Obs → ℝ),
      (∀ i j Y, |decideAt i j Y| ≤ 1) ∧ ∀ Y s, Clean k Y → Shared k allBits Y X →
        Pr[= true | d s (save Y)].toReal = decideAt (ask Y) (answer (ask Y) s) Y

theorem questions_guided (c : ℕ) (hc : c+2 ≤ NativeSparse.price k)
    (hu : NativeRows.rows k (order k) ≤ N) (d : Family) (hd : Questions k c d) : Guided k d := by
  refine ⟨fun _ _ ↦ allBits,fun _ _ _ _ _ _ _ _ ↦ rfl,?_⟩
  intro X s hx
  obtain ⟨L,P,f,hf,he⟩ := hd X hx
  exact ⟨_,_,reply_cost k c hc hu,randomized (roundtrip _ L P f hf),fun Y z hy hh _ ↦ he Y z hy hh⟩

theorem questions_fit (c : ℕ) : ∀ᶠ i in atTop, ∀ d, Questions i c d → Guided i d := by
  filter_upwards [price_grows (c+2),few_rows 1] with i hi hu
  rw [one_mul] at hu
  exact questions_guided i c hi hu

theorem questions_secure (hl : Hard dimension) (P : Poly) (d : Families) (hd : Bounded P d)
    (c : ℕ) (h : ∀ᶠ i in atTop, Questions i c (d i)) : Safe d := by
  refine guided_secure hl P d hd ?_
  filter_upwards [questions_fit c,h] with i hi hi'
  exact hi _ hi'

theorem questions_original (hl : Hard dimension) (P : Poly) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (c : ℕ) (h : ∀ᶠ i in atTop, Questions i c (restored i (d i))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  refine guided_original hl P d hd ?_
  filter_upwards [questions_fit c,h] with i hi hi'
  exact hi _ hi'

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeWindow
