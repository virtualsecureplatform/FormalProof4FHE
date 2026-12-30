module
public import FormalProof4FHE.HasteBoots.HayateRustExternalSites
public import FormalProof4FHE.HasteBoots.HayateRustRounds

@[expose] public section
/-!
# Library calls at sites without an extracted function body
-/
namespace FormalProof4FHE.HasteBoots.HayateRustLibraryCalls

open HayateRustCalls HayateRustSource HayateRustMir HayateRustFlow
open HayateRustSource.External (Declaration atBlock Link)
open HayateRustExternalSites (Resolved)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

deriving instance DecidableEq for HayateRustSource.External.Declaration
inductive Operation
  | digestTest
  | suiteTest
  | baseTest
  | extensionTest
  | parallel
  deriving DecidableEq

def symbol : Operation → String
  | .digestTest => "core::cmp::PartialEq::ne"
  | .suiteTest => "core::cmp::impls::impl::ne"
  | .baseTest => "algebra::goldilocks::impl::eq"
  | .extensionTest => HayateRustOpening.compare
  | .parallel => "rayon::iter::ParallelIterator::try_for_each"

def sample : Operation → Option Link
  | .digestTest => atBlock v16.id 19
  | .suiteTest => atBlock v16.id 30
  | .baseTest => atBlock round.id 11
  | .extensionTest => atBlock batchFold.id 50
  | .parallel => atBlock tablePaths.id 4

def operand : Operation → String
  | .digestTest => "&pcs::utils::hash::Digest512"
  | .suiteTest => "&&str"
  | .baseTest => "&algebra::goldilocks::Goldilocks"
  | .extensionTest =>
    "&algebra::extension::binomial_extension::BinomialExtensionField<algebra::goldilocks::Goldilocks,6>"
  | .parallel => "rayon::range::Iter<usize>"

/-- The comparisons take two operands of the specified type. The
    parallel call takes the concrete indexed range and a closure. -/
def signature (op : Operation) (d : Declaration) :=
  if op = .parallel then
    d.kind = .result ∧ d.unit = true ∧ d.inputs.length = 2 ∧
      d.inputs.head? = some (operand op)
  else
    d.kind = .boolean ∧ d.output = "bool" ∧ d.inputs = [operand op,operand op]

def Library (i j l : Nat) (d : Declaration) :=
  ∃ op, (sample op).map Link.decl = some d ∧ d.symbol = symbol op ∧ signature op d ∧
    (op = .parallel → i = tablePaths.id ∧ j = 4 ∧ l = 1)

theorem checked_signature {op : Operation} {d : Declaration}
    (found : (sample op).map Link.decl = some d) :
    d.symbol = symbol op ∧ signature op d := by
  cases op <;> cases found <;> exact ⟨rfl,by simp only [signature];decide +kernel⟩
private def fromLibrary (i j : Nat) (entry : Link) (op : Operation) :=
  decide ((sample op).map Link.decl = some entry.decl) &&
    (op != .parallel || (i == tablePaths.id && j == 4 && entry.letter == 1))

def excluded (i l : Nat) (name : String) :=
  i = liftChecksOutsideFold.id ∨ i = helper70.id ∨
    (i = liftChecks.id ∧ l = 29) ∨ (i = beep.id ∧ l = 2) ∨
    name = "digest::digest::impl::digest"

private def check (i j : Nat) (entry : Link) :=
  entry.decl.digest.isSome ||
  [Operation.digestTest,.suiteTest,.baseTest,.extensionTest,.parallel].any
    (fromLibrary i j entry) ||
  decide (i = liftChecksOutsideFold.id ∨ i = helper70.id ∨
    (i = liftChecks.id ∧ entry.letter = 29) ∨ (i = beep.id ∧ entry.letter = 2) ∨
    entry.decl.symbol = "digest::digest::impl::digest")

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 60000 in
private theorem all_sites : (List.range count).all (fun i =>
    (methods i).blocks.all fun bb => (atBlock i bb.number).all (check i bb.number)) = true := by
  decide +kernel

theorem classify {i : Nat} {bb : Block} {ref : SiteRef} {name : String} {d : Declaration}
    (top : i < count) (hit : bb ∈ (methods i).blocks) (atSite : Resolved i bb ref name d)
    (missing : d.digest = none) :
    Library i bb.number ref.letter d ∨ excluded i ref.letter d.symbol := by
  have seen := List.all_eq_true.mp (List.all_eq_true.mp all_sites _ (List.mem_range.mpr top)) _ hit
  rw [atSite.1] at seen
  change check _ _ ⟨ref.letter,d⟩ = true at seen
  simp only [check,missing,Option.isSome_none,Bool.false_or,Bool.or_eq_true,
    decide_eq_true_eq] at seen
  rcases seen with fromList|out
  · obtain ⟨op,_,ok⟩ := List.any_eq_true.mp fromList
    simp only [fromLibrary,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
      decide_eq_true_eq] at ok
    obtain ⟨sym,sig⟩ := checked_signature ok.1
    refine .inl ⟨op,ok.1,sym,sig,fun h => ?_⟩
    obtain ⟨⟨i,j⟩,l⟩ := ok.2.resolve_left (fun ne => ne h)
    exact ⟨i,j,l⟩
  · exact .inr out
/-- With the prepared profile the zero-sample edge bypasses the
    alternative slice-length call, even for malformed submissions. -/
theorem disabled {α D : Type} {m : Model α} {a : Call α} {r : Local α}
    {es : List (Event D)} {e : Event D}
    (off : a.arg 6 = .word 0) (run : Accepts ((library beep.id).active m a r) es)
    (mem : e ∈ es) : e.letter ≠ 2 := by
  let empty := (a.arg 2).len == 0
  have subset : Accepts (narrow beep.code beep.guards (HayateRustRounds.enabled empty)) es :=
    accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag)
      (fun g _ h => HayateRustRounds.admitted r off g h) run
  have check : ∀ b, confines (narrow beep.code beep.guards (HayateRustRounds.enabled b))
      (HayateRustRounds.permits b) (beep.reachable b) = true := by
    intro b
    cases b <;> decide +kernel
  have allowed := confined (check empty) subset e mem
  intro eq
  simp [HayateRustRounds.permits,eq] at allowed
end
end FormalProof4FHE.HasteBoots.HayateRustLibraryCalls
