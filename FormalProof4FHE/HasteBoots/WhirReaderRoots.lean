module
public import FormalProof4FHE.HasteBoots.WhirProbeFold

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirReaderRoots
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirMultiProof (Cache extWord)
open WhirDynamicPlan (Block count requests slot)
open WhirNonceLocator (Locator)
open WhirMainFold (Edge)
open WhirPriorScalars (View)
open WhirOodBinding (Root)
open WhirRootReader (digest)
open WhirScalarRoots (Reads word transform pair)
open WhirProbeFold (Limited)
open WhirMainCache (withWord pointAt)
open WhirGoldFour (K)
open WhirMainRouting (readers)
open WhirMainInner (Round)
noncomputable section
set_option maxRecDepth 20000

variable {S R : Type} {b k d t g N M q n : ℕ}
    (step : S → OracleMachine.Command S R) (ctx pr : Digest)

def atKey (p : Block b k) (xs : Input) : Block b k :=
  {p with init := fun _ => p.init xs}

def Access (n : ℕ) (data : Cache → Block b k) :=
  ∀ xs, Reads n (fun c => atKey (data c) xs)

theorem initial (p : Block b k) : Access 0 (fun _ => p) :=
  fun xs => WhirScalarRoots.constant (atKey p xs)

theorem attachWord (z : Locator N) (width fold round : ℕ) (data : Cache → Block b k)
    (hb : b ≤ 15) (hk : k ≤ 4) (ok : Access n data) :
    Access (n+1) (fun c => withWord ctx pr z width fold round (fun _ => c) (data c)) := by
  intro xs
  let root := digest (pointAt pr z fold round xs)
  let build := fun (p : Block b k) (w : Fin (2^b) → WhirCosetFold.Block K k) =>
    {p with init := fun _ v =>
      (w,{(p.init xs v).2 with size := 2^width, row := fun _ => 0})}
  exact transform (pair (ok xs) (word ctx (round+1) root hb hk)) (fun a => build a.1 a.2)

variable (c : Edge S R q b k d t g) (round : ℕ) (z : Locator N)
    (data : Cache → Block b k) (dest : Cache → Input → Root d)

def routed (old : Cache) : Round S R q b k d :=
  readers step c round z (data old) (fun xs _ => dest old xs)

def Alpha (pr : Digest) (a : Cache → Round S R q b k d) (n : ℕ) :=
  Limited pr (fun old => (a old).r) (fun old => (a old).plan) (fun old => (a old).read) n ∧
  ∀ i, Limited pr (fun old => (a old).r) (fun old => (a old).plan) (fun old => (a old).states i) n

theorem alpha (ok : Access n data) : Alpha c.profile (routed step c round z data dest) n := by
  let use := fun (p : Block b k) => readers step c round z p (fun x _ => dest (fun _ => none) x)
  constructor
  · intro xs
    exact transform (ok (xs.take (z.offset (z.locate xs)))) (fun p w =>
      (use p).read xs (WhirTotalView.view c.profile xs (use p).plan w))
  intro i xs
  exact transform (ok (xs.take (z.offset (z.locate xs)))) (fun p w =>
    (use p).states i xs (WhirTotalView.view c.profile xs (use p).plan w))

def shifted (xs : Input) :=
  xs.take (WhirSchedule.position c.profile round k (z.offset (z.locate xs)))

def shiftInput (xs : Input) := (shifted c round z xs).take (z.offset (z.locate xs))

def reduced (old : Cache) (xs : Input) :=
  readers step c round z (atKey (data old) (shiftInput c round z xs))
    (fun _ _ => dest old (shifted c round z xs))

theorem shift_eq (old : Cache) (xs : Input) (j : WhirCandidateLedger.Slot)
    (v : View (count N (data old))) :
    (routed step c round z data dest old).shifts j xs v =
      (reduced step c round z data dest old xs).shifts j xs v := by
  simp only [routed,reduced,readers,WhirMainRouting.shift,WhirDynamicPlan.point]
  rfl

def Gamma (pr : Digest) (a : Cache → Round S R q b k d) (n : ℕ) :=
  ∀ i, Limited pr (fun old => (a old).r) (fun old => (a old).plan) (fun old => (a old).shifts i) n

theorem gamma (ok : Access n data) (target : ∀ xs, Reads 1 (fun old => dest old xs)) :
    Gamma c.profile (routed step c round z data dest) (n+1) := by
  intro i xs
  let use := fun (p : Block b k) (dst : Root d) => readers step c round z p (fun _ _ => dst)
  have h := transform (pair (ok (shiftInput c round z xs)) (target (shifted c round z xs)))
    (fun a w => (use a.1 a.2).shifts i xs (WhirTotalView.view c.profile xs (use a.1 a.2).plan w))
  convert h using 1
  funext old w
  exact shift_eq step c round z data dest old xs i _

variable (next : Locator M) (w f : ℕ)

def installed (old : Cache) :=
  WhirMainRouting.install step c round z (data old) (fun xs _ => dest old xs)

def carry (old : Cache) :=
  WhirMainCarry.block (installed step c round z data dest old) next w f

/-- The next block evaluates exactly one earlier shift. Its offset is
computed before accessing the cache. -/
theorem carry_access (ok : Access n data) (target : ∀ xs, Reads 1 (fun old => dest old xs)) :
    Access (n+1) (carry step c round z data dest next w f) := by
  intro xs
  let len := next.offset (next.locate xs) - WhirRowReplay.stride c.profile WhirSharedSumcheck.gammaTag
  let pre := xs.take len
  let use := fun (p : Block b k) (dst : Root d) =>
    WhirMainRouting.install step c round z p (fun _ _ => dst)
  have h := transform (pair (ok (shiftInput c round z pre)) (target (shifted c round z pre)))
    (fun a => atKey (WhirMainCarry.block (use a.1 a.2) next w f) xs)
  convert h using 1
  funext old
  let orig := installed step c round z data dest old
  let trimmed := use (atKey (data old) (shiftInput c round z pre)) (dest old (shifted c round z pre))
  have eq : WhirMainCarry.read orig next xs = WhirMainCarry.read trimmed next xs := by
    funext v
    exact congrArg (fun sh : WhirSharedSumcheck.Shift =>
      sh.next (v (Fin.natAdd orig.r (next.locate xs))))
      (shift_eq step c round z data dest old pre 0
        (WhirPriorScalars.back orig.profile orig.plan len (fun j => v (j.castAdd M))))
  change atKey (WhirMainCarry.block orig next w f) xs =
    atKey (WhirMainCarry.block trimmed next w f) xs
  simp only [atKey,WhirMainCarry.block,eq]
  rfl

def Final (pr : Digest) (a : Cache → WhirMainInner.Reader 12) (n : ℕ) :=
  Limited pr (fun old => (a old).r) (fun old => (a old).plan) (fun old => (a old).read) n ∧
  ∀ i, Limited pr (fun old => (a old).r) (fun old => (a old).plan) (fun old => (a old).states i) n

theorem terminal (cfg : WhirOodBinding.Config 12 3 6 39 g) (data : Cache → Block 12 3)
    (ok : Access n data) :
    Final cfg.profile (fun old => WhirMainRouting.lastReader z cfg (data old)) n := by
  let use := WhirMainRouting.lastReader z cfg
  constructor
  · intro xs
    exact transform (ok (xs.take (z.offset (z.locate xs)))) (fun p w =>
      (use p).read xs (WhirTotalView.view cfg.profile xs (use p).plan w))
  intro i xs
  exact transform (ok (xs.take (z.offset (z.locate xs)))) (fun p w =>
    (use p).states i xs (WhirTotalView.view cfg.profile xs (use p).plan w))

end
end FormalProof4FHE.HasteBoots.WhirReaderRoots
