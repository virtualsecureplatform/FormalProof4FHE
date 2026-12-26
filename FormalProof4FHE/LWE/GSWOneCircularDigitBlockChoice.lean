import FormalProof4FHE.LWE.GSWOneCircularDigitStreamSecurity

/-! # Using either endpoint or the responses for each selected product digit -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitBlock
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

/-! ## A local choice of the private input at each active digit -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "R" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "pub" => publicSamples k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "Level" => Fin Wg
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "V" => Fin (dimension k) → ZMod (modulus k)

variable (T : Finset (Fin (dimension k)))

/-- The private input opposite the binary update can be the response
vector or a row of the mask matrix whose secret bit must be set. -/
def Fits (F : Fun) (b : ℕ) :=
  ∀ c l, l < W → Relevant k T c l →
    Flat k F c l ((2:ℝ)^b) ∨
    ∃ i, (∀ s, Needed k T s c l → s i = true) ∧ AtRow k F i c l ((2:ℝ)^b)

theorem active (F : Fun) {b : ℕ} (hb : b + 2*k ≤ N) (h : Fits k T F b) :
    ActiveBudget k T F ((1/2:ℝ)^k) := by
  intro c l hl hr
  rcases h c l hl hr with h0|⟨i,hi,h1⟩
  · obtain ⟨a,ha,ht⟩ := DigitSlice.envelope k F c l h0 (by positivity) (DigitSlice.room k hb)
    exact ⟨a,ha,fun s ↦ ⟨(abs_nonneg _).trans (ht s 0),fun _ ↦ ht s⟩⟩
  obtain ⟨a,ha,ht⟩ := DigitOwner.envelope k F i c l h1 (by positivity) (DigitSlice.room k hb)
  exact ⟨a,ha,fun s ↦ ⟨(ht s).1,fun hs ↦ (ht s).2 (hi s hs)⟩⟩

theorem location {c : Col} {l : ℕ} (hr : Relevant k T c l) :
    ∃ (i r : Pos) (d : Level), c = levelRow k (i,r.succ) d ∧ i ∈ T ∧ r ∈ T ∧
      i ≠ r ∧ d.val ≤ l ∧ ∀ s, Needed k T s c l → s i = true ∧ s r = true := by
  obtain ⟨i,r,d,ha,hi,hr,hir,hd⟩ := hr
  have he : c = levelRow k (i,r.succ) d := by
    revert ha
    apply NativePad.columns k (P := fun a ↦ address k a = some (i,r,d) →
      a = levelRow k (i,r.succ) d) _ _ c
    · intro a
      simp [address_public]
    intro x u m
    cases u using Fin.cases with
    | zero => simp [address_body]
    | succ z =>
      simp only [address_pair,Option.some.injEq,Prod.mk.injEq]
      rintro ⟨rfl,rfl,rfl⟩
      rfl
  refine ⟨i,r,d,he,hi,hr,hir,hd,?_⟩
  intro s hn
  obtain ⟨a,b,u,hu,hv,_⟩ := hn
  rw [ha] at hu
  simp only [Option.some.injEq,Prod.mk.injEq] at hu
  obtain ⟨rfl,rfl,rfl⟩ := hu
  exact hv.2.2.2

def Protocols (F : Fun) (b : ℕ) :=
  ∀ (i r : Pos), i ∈ T → r ∈ T → i ≠ r → ∀ (d : Level) (j : ℕ), d.val ≤ j → j < W →
    let c := levelRow k (i,r.succ) d
    (∀ A : Mask, NativeSparse.Random 1 b (fun (y : Body) (x : Ks) ↦
      F (A + maskAt k c ((2:R)^j • (binaryEmbed x : V)),y))) ∨
    ∃ p, (p = i ∨ p = r) ∧ ∀ A y, NativeSparse.Random 1 b (table k F p c j A y)

theorem via_protocols {F : Fun} {b : ℕ} (h : Protocols k T F b) : Fits k T F b := by
  intro c l hl ht
  obtain ⟨i,r,d,rfl,hi,hr,hir,hd,hs⟩ := location k T ht
  rcases h i r hi hr hir d l hd hl with h0|⟨p,hp,h1⟩
  · left
    intro A y
    exact NativeDiagonal.random_energy ((h0 A).pull y id)
  right
  refine ⟨p,?_,?_⟩
  · intro s hn
    rcases hp with rfl|rfl
    · exact (hs s hn).1
    · exact (hs s hn).2
  intro y A t
  exact NativeDiagonal.random_energy ((h1 A y).pull t id)

end

/-! ## Comparison on a block admitting different protocols at each digit -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Body" => Correction.Affine.Body k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Cells" => Finset (Fin (dimension k))
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "Level" => Fin Wg
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "S" => StoredParity.Circuit.wires k

variable (T : Finset (Fin (dimension k)))

theorem finite (χ : ProbComp R) (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
    (hp : Price k χ d ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
    (f : ViewObserver k) (hf : Mixture S f (P.eval k)) (ht : d ≤ T.card)
    {b : ℕ} (hb : b + 2*k ≤ N) (h : Fits k T (out k f) b) :
    advantage g N pub χ f ≤ residual k + δ + δ := by
  obtain ⟨a,ha,hu⟩ := DigitSlice.collect_active k T _ (by positivity) (active k T _ hb h)
  exact (DigitSlice.finite k T χ P hp hδ f hf ht a ha).trans
    (add_le_add (add_le_add hu le_rfl) le_rfl)

def Access (F : Fun) (w v : ℕ) :=
  ∀ (i r : Pos), i ∈ T → r ∈ T → i ≠ r → ∀ (d : Level) (y : Body),
    DigitStream.Coins k (levelRow k (i,r.succ) d) w v (fun A ↦ F (A,y))

theorem protocols {F : Fun} {w v : ℕ} (h : Access k T F w v) :
    Protocols k T F (DigitStream.cost k w v) := by
  intro i r hi hr hir d j _ _
  right
  exact ⟨i,.inl rfl,fun A y ↦ DigitStream.coins k i _ j A (h i r hi hr hir d y)⟩

def Eligible (d : ℕ) (f : ViewObserver k) :=
  ∃ (A : Cells) (b : ℕ),
    d ≤ A.card ∧ b + 2*k ≤ N ∧ Fits k A (out k f) b

theorem eligible {d w v : ℕ} {f : ViewObserver k} (ha : d ≤ T.card)
    (hw : DigitStream.cost k w v + 2*k ≤ N) (h : Access k T (out k f) w v) :
    Eligible k d f :=
  ⟨T,_,ha,hw,via_protocols k T (protocols k T h)⟩

theorem bound (χ : ProbComp R) (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
    (hp : Price k χ d ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
    (f : ViewObserver k) (hf : Mixture S f (P.eval k)) (h : Eligible k d f) :
    advantage g N pub χ f ≤ residual k + δ + δ := by
  obtain ⟨A,b,ha,hb,ht⟩ := h
  exact finite k A χ P hp hδ f hf ha hb ht

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitBlock
