import FormalProof4FHE.LWE.GSWOneCircularSplitLiftBatch

/-! # A smaller-modulus simulation of the original public subset sums -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FreshLift
open OracleComp Matrix
open scoped FormalProof4FHE
open GSWSelfKey Prediction
open Finset
open TriangleCenter (yes)
open Recycle (encode recycle)
open IntervalCover (errors)
open NativeResize (widen)
open Extrapolate (score)
open NativePad (avg_prod)
open PublicSubset (uniform)
open SplitLift (offset limit)
open TicketShift (label)

section

variable {q u v n m c ρ r : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "Q" => ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Low" => BatchTranscript (ZMod u) n m
local notation "High" => BatchTranscript (ZMod v) n m
local notation "Back" a:arg => BatchTranscript (ZMod a) n c
local notation "Body" a:arg => Fin m → ZMod a
local notation "Tickets" a:arg b:arg => Fin a → Fin (2*b+1)
variable {I : Type} [Fintype I] [Nonempty I] [SampleableType I]
local notation "Tape" => Fin c → I
local notation "Select" => I → Fin m → Bool
local notation "Test" => BatchTranscript (ZMod q) n m → BatchTranscript (ZMod q) n c → ProbComp Bool
local notation "In" => BatchTranscript (ZMod v) n (m+c)
local notation "Mask" a:arg => Fin m → Fin n → ZMod a
local notation "Tail" a:arg => Fin c → Fin n → ZMod a
local notation "Seed" a:arg => (Fin a → ZMod u) × (Fin a → Fin (2*ρ+1))
local notation "Draw" a:arg b:arg => UniformInterval.draw a b
local notation "Sample" a:arg b:arg t:arg => UniformInterval.sample a b t

/-! ## Lifting a key batch and a challenge batch with the same error table -/

abbrev Coins (u n m c r : ℕ) (I : Type) :=
  BatchTranscript (ZMod u) n m × BatchTranscript (ZMod u) n c ×
    (Fin m → Fin (2*r+1)) × (Fin c → I)

def build (q : ℕ) [NeZero q] (s : Select) (Z : Coins u n m c r I) (X : In) :
    BatchTranscript (ZMod q) n m × BatchTranscript (ZMod q) n c :=
  (widen q Z.1 (SplitLift.take (Fin.castAdd c) X) (errors r Z.2.2.1),
    widen q Z.2.1 (SplitLift.take (Fin.natAdd m) X)
      (fun j ↦ label q Z.2.2.1 (s (Z.2.2.2 j))))

/-- The simulator selects fresh low digits and an independent error
table. Its inputs are ordinary samples and independent random coins. -/
def run (u r : ℕ) [NeZero u] (s : Select) (K : Test) (X : In) : ProbComp Bool := do
  let Z ← $ᵗ Coins u n m c r I
  Function.uncurry K (build q s Z X)

def onPair (u r : ℕ) [NeZero u] (s : Select) (K : Test)
    (X : High) (Y : Back v) : ProbComp Bool := do
  let Z ← $ᵗ Coins u n m c r I
  K (widen q Z.1 X (errors r Z.2.2.1))
    (widen q Z.2.1 Y (fun j ↦ label q Z.2.2.1 (s (Z.2.2.2 j))))

omit [NeZero v] in
theorem toss (s : Select) (K : Test) (X : High) (Y : Back v) :
    yes (onPair u r s K X Y) = 𝔼 L : Low, 𝔼 H : Back u, 𝔼 e : Tickets m r, 𝔼 t : Tape,
      yes (K (widen q L X (errors r e)) (widen q H Y (fun j ↦ label q e (s (t j))))) := by
  rw [onPair,uniform,avg_prod (X := Low)]
  simp only [avg_prod (X := Back u),avg_prod (X := Tickets m r)]

theorem ideal (hq : q = u*v) (r : ℕ) (s : Select) (K : Test) :
    score ($ᵗ (In)) (run u r s K) =
      𝔼 X : Raw, 𝔼 Y : Back q, yes (K X Y) := by
  refine (SplitLift.uniform_blocks (onPair u r s K)).trans ?_
  simp only [toss]
  simp only [expect_comm (ι := Back v) (κ := Low),expect_comm (ι := High) (κ := Low),
    expect_comm (ι := Back v) (κ := Back u),expect_comm (ι := High) (κ := Back u),
    expect_comm (ι := Back v) (κ := Tickets m r),expect_comm (ι := High) (κ := Tickets m r),
    expect_comm (ι := Back v) (κ := Tape),expect_comm (ι := High) (κ := Tape)]
  simp only [expect_comm (ι := Back u) (κ := Tickets m r),
    expect_comm (ι := Low) (κ := Tickets m r),expect_comm (ι := Back u) (κ := Tape),
    expect_comm (ι := Low) (κ := Tape),expect_comm (ι := Back u) (κ := High)]
  have hw (f : Body q) (g : Fin c → Q) :
      (𝔼 L : Low, 𝔼 X : High, 𝔼 H : Back u, 𝔼 Y : Back v,
        yes (K (widen q L X f) (widen q H Y g))) = 𝔼 X, 𝔼 Y, yes (K X Y) := by
    refine Eq.trans ?_ (NativeResize.widen_uniform hq f (fun X ↦ 𝔼 Y, yes (K X Y)))
    refine expect_congr rfl fun L _ ↦ expect_congr rfl fun X _ ↦ ?_
    exact NativeResize.widen_uniform hq g (fun Y ↦ yes (K (widen q L X f) Y))
  simp only [hw,expect_const univ_nonempty]

/-! ## Coupling the two blocks at the original modulus -/

noncomputable def moved (A : Mask q) (s : Bits n) (z : Seed m) (f : Body q) (hq : q = u*v) : Raw :=
  encode (binaryEmbed s) A (f + fun j ↦ (offset hq s z A j:Q))

theorem pair (hq : q = u*v) (s : Bits n) (f : Body q) (g : Fin c → Q)
    (K : Test) :
    (𝔼 z : Seed m, 𝔼 w : Seed c, 𝔼 A : Mask q, 𝔼 C : Tail q,
      yes (K (moved A s z f hq) (moved C s w g hq))) =
    𝔼 A : Mask v, 𝔼 a : Tickets m ρ, 𝔼 C : Tail v, 𝔼 b : Tickets c ρ, 𝔼 L : Low, 𝔼 H : Back u,
      yes (K (widen q L (encode (binaryEmbed s) A (errors ρ a)) f)
        (widen q H (encode (binaryEmbed s) C (errors ρ b)) g)) := by
  simp only [expect_comm (ι := Seed c) (κ := Mask q)]
  let F (X : Raw) := 𝔼 w : Seed c, 𝔼 C : Tail q, yes (K X (moved C s w g hq))
  refine (SplitLift.mean hq s ρ f F).trans ?_
  refine expect_congr rfl fun A _ ↦ expect_congr rfl fun a _ ↦ ?_
  simp only [expect_comm (ι := Tail v) (κ := Low),expect_comm (ι := Tickets c ρ) (κ := Low)]
  refine expect_congr rfl fun L _ ↦ ?_
  exact SplitLift.mean hq s ρ g
    (fun Y ↦ yes (K (widen q L (encode (binaryEmbed s) A (errors ρ a)) f) Y))

/-- The real lifted test expressed on the two independently uniform
large masks. Only its response offsets involve the small LWE errors. -/
theorem raised (hq : q = u*v) (r : ℕ) (p : Select) (K : Test) (s : Bits n) :
    score (Tangent.Twin.fixed (Draw v ρ) (m+c) s) (run u r p K) =
      𝔼 z : Seed m, 𝔼 w : Seed c, 𝔼 A : Mask q, 𝔼 C : Tail q, 𝔼 e : Tickets m r, 𝔼 t : Tape,
        yes (K (moved A s z (errors r e) hq)
          (moved C s w (fun j ↦ label q e (p (t j))) hq)) := by
  refine (SplitLift.blocks s ρ (onPair u r p K)).trans ?_
  simp only [toss]
  simp only [expect_comm (κ := Tickets m r) (ι := Back u),
    expect_comm (κ := Tickets m r) (ι := Low),
    expect_comm (κ := Tickets m r) (ι := Tickets c ρ),
    expect_comm (κ := Tickets m r) (ι := Tail v),
    expect_comm (κ := Tickets m r) (ι := Tickets m ρ),
    expect_comm (κ := Tickets m r) (ι := Mask v),
    expect_comm (κ := Tickets m r) (ι := Tail q),
    expect_comm (κ := Tickets m r) (ι := Mask q),
    expect_comm (κ := Tickets m r) (ι := Seed c),
    expect_comm (κ := Tickets m r) (ι := Seed m)]
  simp only [expect_comm (κ := Tape) (ι := Back u),
    expect_comm (κ := Tape) (ι := Low),expect_comm (κ := Tape) (ι := Tickets c ρ),
    expect_comm (κ := Tape) (ι := Tail v),expect_comm (κ := Tape) (ι := Tickets m ρ),
    expect_comm (κ := Tape) (ι := Mask v),expect_comm (κ := Tape) (ι := Tail q),
    expect_comm (κ := Tape) (ι := Mask q),expect_comm (κ := Tape) (ι := Seed c),
    expect_comm (κ := Tape) (ι := Seed m)]
  refine expect_congr rfl fun e _ ↦ expect_congr rfl fun t _ ↦ ?_
  exact (pair (ρ := ρ) hq s (errors r e) (fun j ↦ label q e (p (t j))) K).symm

/-! ## Lifting the key and the original subset-sum challenge -/

def actual (p : Select) (K : Test) (X : Raw) : ProbComp Bool := do
  let t ← $ᵗ Tape
  K X (recycle X (p ∘ t))

/-- The table in the first experiment has all the original rows and
bounded-retry errors. The second experiment uses a single smaller-modulus
batch for the fixed secret, followed by the explicit simulator. -/
theorem real (hq : q = u*v) (hr : 2*r+1 ≤ q) (ht : 2*((m+1)*limit n u ρ) ≤ r)
    (t : ℕ) (p : Select) (hp : Function.Injective p) (K : Test) (s : Bits n) :
    |score (Tangent.Twin.fixed (Sample q r t) m s) (actual p K) -
      score (Tangent.Twin.fixed (Draw v ρ) (m+c) s) (run u r p K)| ≤
      PublicSubset.cost q r m n c (limit n u ρ) (Fintype.card I) t := by
  rw [raised hq,SplitLift.fixed]
  rw [← expect_const (ι := Seed m) univ_nonempty (𝔼 A : Mask q, yes (do
        let e ← ProbComp.sampleIID m (Sample q r t)
        actual p K (encode (binaryEmbed s) A e))),← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun z _ ↦ ?_)
  rw [← expect_const (ι := Seed c) univ_nonempty (𝔼 A : Mask q, yes (do
        let e ← ProbComp.sampleIID m (Sample q r t)
        actual p K (encode (binaryEmbed s) A e))),← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun w _ ↦ ?_)
  let F (A : Mask q) (C : Tail q) (e : Body q) (f : Fin c → Q) :=
    K (encode (binaryEmbed s) A e) (encode (binaryEmbed s) C f)
  have h := PublicSubset.simulate hr ht t p hp
    (fun A _ ↦ offset hq s z A) (fun _ C ↦ offset hq s w C)
    (fun A _ j ↦ SplitLift.offset_le hq s z A j)
    (fun _ C j ↦ SplitLift.offset_le hq s w C j) F
  simp only [actual,Recycle.encode_mix]
  exact h

end

end FormalProof4FHE.LWE.GSWOneCircular.FreshLift
