import FormalProof4FHE.LWE.GSWOneCircularDigitScheduleChoice

/-! # Charging the whole computation on each accepting path -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitSchedule
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open NativeSparse (Tree Random)
open DigitSlice (Observers Noises Secure maskAt)
open IntervalBits (out)
open NativeFixedBody (patch)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open GSWQuadraticPreimageGSW
open NativeHints (address address_pair address_public address_body)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open DigitSlice (Flat face Relevant Needed ActiveBudget coefficient residual)
open DigitOwner (AtRow table)
open DigitStream (Machine Run visit finish nextState simulate send sendRight leftState
  columns changeMask localColumn)
open NativeLibrary (Free Sparse first library first_free first_gate gateBound gate_bound)
open DigitProbe (Link Private PrivateCoins Interior)
open Extrapolate (score)
open Sketch (accept)
open Switch.Slice.Partial.Graph.Gates.Unread (Entries rows heavy)

/-! ## Making each chosen part a test on a fixed block -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "S" => StoredParity.Circuit.wires k

local notation "Idx" => Fin (Nat.choose (dimension k) 2 + 1)
local notation "Book" => Fin (Nat.choose (dimension k) 2 + 1) → Finset (Fin (dimension k))

local notation "tap" F:arg => fun x ↦ (pure (F x) : ProbComp Bool)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {f : StoredParity.Circuit.View k → Bool} (p : Plan k f)

theorem interior (B : Book) (m : ℕ) (h : Avoids k p B m) (a : Idx) :
    Interior k (B a) (out k (piece k p B m a)) m := by
  intro i hi j hj hij d
  let c : Col := levelRow k (i,j.succ) d
  let K := choosePath k p B m a
  let D := logVisits p.D K
  obtain ⟨v,hv,ht⟩ := cap (price k p c) m (fun x ↦ (p.trace x).count c)
  left
  apply DigitProbe.pure_score
  refine ⟨_,D,p.ask c,p.reply c,v,(fun y ↦ (p.init y,[])),hv,
    log_link p.D K (p.link i j hij d),?_⟩
  intro A y
  refine ⟨p.trace (save (A,y)),?_,?_⟩
  · rw [value]
    exact log_initial p.D K (p.run A y)
  intro hn
  obtain ⟨hf,he⟩ := nonzero k p B m a (A,y) hn
  have hg := h _ hf
  rw [he] at hg
  exact ht _ (away k (price k p) m (B a) i j hi hj hij _ hg d)

theorem expansion (P J : Polynomial ℕ) {d m : ℕ} (hd : 2 ≤ d) (hn : d ≤ N)
    (hm : m + 2*k ≤ N) (h : Total k p d m)
    (hg : Cheap k (marks k p m) (J.eval k)) (hf : Builds S {f} (P.eval k)) :
    DigitBlock.Expansion k d ((gates P J).eval k) (pieces.eval k) (tap f) 0 := by
  obtain ⟨B,hB,he⟩ := select k p hd hn h
  refine ⟨Idx,inferInstance,fun _ ↦ 1,piece k p B m,?_,?_,?_⟩
  · simpa using (Nat.cast_le (α := ℝ)).mpr (pieces_bound k)
  · intro a
    exact ⟨keep_size k B _ P J hg f hf a,DigitProbe.eligible k (B a) _ (hB a).ge hm
      (interior k p B m he a)⟩
  intro x
  simp only [piece,one_mul,partition,sub_self,abs_zero,le_refl]

theorem finite (χ : ProbComp R) (P J : Polynomial ℕ) {d m : ℕ} (hd : 2 ≤ d) (hn : d ≤ N)
    (hm : m + 2*k ≤ N) (h : Total k p d m)
    (hg : Cheap k (marks k p m) (J.eval k)) (hf : Builds S {f} (P.eval k))
    {δ : ℝ} (hp : Price k χ d ((queryPoly (gates P J)).eval k) 1 δ) (hδ : 0 ≤ δ) :
    advantage g N pub χ (tap f) ≤ pieces.eval k * (residual k + δ + δ) := by
  have he := expansion k p P J hd hn hm h hg hf
  simpa only [add_zero] using DigitBlock.expand_bound k χ (gates P J) hp hδ (tap f) he

end

/-! ## Randomized schedules, including different implementations for each coin -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "S" => StoredParity.Circuit.wires k

local notation "Fn" => StoredParity.Circuit.View k → Bool

local notation "tap" F:arg => fun x ↦ (pure (F x) : ProbComp Bool)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-- The gate bounds are uniform. Each coin may choose its own device and
its own prices. The payload and the expensive-pair flags have circuits. -/
def Allowed (d n r : ℕ) (F : ViewObserver k) :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (f : I → (Fn)),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, Builds S {f i} n ∧ ∃ (p : Plan k (f i)) (m : ℕ),
      m+2*k ≤ N ∧ Total k p d m ∧ Cheap k (marks k p m) r) ∧
    ∀ X, accept (F X) = ∑ i, w i * accept (pure (f i X))

theorem pure_allowed (d n r : ℕ) (f : Fn) (hf : Builds S {f} n)
    (p : Plan k f) (m : ℕ) (hm : m+2*k ≤ N) (h : Total k p d m)
    (hp : Cheap k (marks k p m) r) : Allowed k d n r (tap f) := by
  exact ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ f,by simp,by simp,
    fun _ ↦ ⟨hf,p,m,hm,h,hp⟩,by simp⟩

theorem randomized (χ : ProbComp R) (P J : Polynomial ℕ) {d : ℕ}
    (hd : 2 ≤ d) (hn : d ≤ N) (F : ViewObserver k)
    (h : Allowed k d (P.eval k) (J.eval k) F)
    {δ : ℝ} (hp : Price k χ d ((queryPoly (gates P J)).eval k) 1 δ) (hδ : 0 ≤ δ) :
    advantage g N pub χ F ≤ pieces.eval k * (residual k + δ + δ) := by
  obtain ⟨I,hI,w,f,hw,hs,ht,he⟩ := h
  let G : I → ViewObserver k := fun i ↦ tap (f i)
  let A := GSWOneCircular.real g N pub χ
  let B := GSWOneCircular.zero g N pub χ
  have hx (X) : |accept (F X) - ∑ i, w i * accept (G i X)| ≤ 0 := by
    rw [he]
    simp [G]
  have ha : 0 ≤ ((pieces.eval k:ℕ):ℝ) * (residual k + δ + δ) := by
    unfold DigitSlice.residual
    positivity
  have hu : (∑ i, |w i|) ≤ 1 := by simpa only [abs_of_nonneg (hw _)] using hs.le
  have hv (i) : |score A (G i) - score B (G i)| ≤
      pieces.eval k * (residual k + δ + δ) := by
    obtain ⟨hf,p,m,hm,hb,hc⟩ := ht i
    exact finite k p χ P J hd hn hm hb hc hf hp hδ
  have ht' := DigitBlock.combine w (fun i ↦ score A (G i)) (fun i ↦ score B (G i))
    hu ha hv (DigitBlock.linear A F w G hx) (DigitBlock.linear B F w G hx)
  rw [one_mul,add_zero,add_zero] at ht'
  exact ht'

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitSchedule
