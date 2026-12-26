module
public import FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalCompiler

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalVisible
open InputIndexedOracle MeasureTheory
open WhirDynamicScript (Salt Reply Op)
open WhirDynamicGame (Entry Registry Realization decideReply advance)
open WhirConcreteV13Protocol (Pair Pads Command Client encode compile)
open WhirConcreteV13Profile (config)
open WhirHonestNativePublic (Trusted)
open WhirHonestStreamDesign (Request)
open WhirConcreteV13ClassicalDomain (Raw route session outside)
open scoped Classical
noncomputable section

open WhirConcreteV13ClassicalMachine (Machine)
open WhirConcreteV13ClassicalCompiler (simulate)
open WhirPooledLedger (alert problem)
open WhirMultiObserve (branch Seen)
open WhirPooledJoint (event)
open WhirConcreteV13Setup (setup keyRoots trusted)
open WhirConcreteV13Key (Coins)
open WhirMultiDomains (tapes)
variable {n : ℕ} {S : Type} (fit : n ≤ 2^64) (t : Trusted)
    (pads : Fin n → Pads) (i : Fin n)

abbrev Sample (n : ℕ) := World × Realization n

def test (g : World → Client n) (d : Registry n) (W : ℕ) :=
  {z : Sample n | alert t config z.2 i (compile pads (g z.1)) d W}

theorem call (l : Fin n) (a : Command) (f : World → Reply → Client n)
    (d : Registry n) (W : ℕ)
    (tail : ∀ r d' w, MeasurableSet (test t pads i (fun v => f v r) d' w)) :
    MeasurableSet (test t pads i (fun v => .step l a (f v)) d W) := by
  let op := encode (pads l) a
  have m := WhirMultiObserve.pair (WhirDynamicGame.observed t config l (d l) op)
    (WhirPooledVisible.spent t config l (d l) op)
  let rest := fun (r : Reply) => Function.update d l (advance (d l) op r)
  refine branch (f := fun z : Sample n =>
      (decideReply t config (z.2 l) (d l) op, WhirPooledLedger.fee t config (z.2 l) (d l) op))
    (fun x => measurable_snd (m x))
    (fun x z => x.2 ≤ W ∧ ((l = i ∧ problem t config (z.2 l) (d l) op) ∨
      alert t config z.2 i (compile pads (f z.1 x.1)) (rest x.1) (W-x.2))) ?_
  intro x
  by_cases h : x.2 ≤ W
  · by_cases eq : l = i
    · simp only [h,eq,true_and]
      subst l
      exact (measurable_snd (WhirPooledVisible.point t config i (d i) op)).union
        (tail x.1 (rest x.1) (W-x.2))
    · simp only [h,eq,false_and,false_or,true_and]
      exact tail x.1 (rest x.1) (W-x.2)
  · simp [h]

variable (m : Machine n S)

theorem visible (fuel : ℕ) (s : S) (d : Registry n) (W : ℕ) :
    MeasurableSet (test t pads i (fun v => simulate fit t v m fuel s) d W) := by
  induction fuel generalizing s d W with
  | zero => exact MeasurableSet.empty
  | succ fuel ih =>
    simp only [simulate]
    cases m s with
    | halt => exact MeasurableSet.empty
    | localStep k => exact ih k d W
    | publicKey k => exact ih (k t) d W
    | register l xy k =>
      exact call t pads i l (.register xy)
        (fun v r => simulate fit t v m fuel (k r)) d W (fun r => ih (k r))
    | submit l q k =>
      exact call t pads i l (.submit q)
        (fun v r => simulate fit t v m fuel (k r)) d W (fun r => ih (k r))
    | read x off len k =>
      dsimp only
      cases route fit x with
      | some a =>
        exact call t pads i a.i (WhirConcreteV13ClassicalCompiler.query a off len)
          (fun v r => simulate fit t v m fuel (k (WhirConcreteV13ClassicalCompiler.answer r)))
          d W (fun r => ih _)
      | none =>
        have obs := WhirMultiObserve.map (WhirMultiObserve.read x off len) List.ofFn
        exact branch (f := fun z : Sample n => bytes z.1 x off len) (fun r => measurable_fst (obs r))
          (fun r z => z ∈ test t pads i (fun v => simulate fit t v m fuel (k r)) d W)
          (fun r => ih (k r) d W)

variable (a : Coins) (fuel : ℕ) (s : S) (W : ℕ)

def key (u : World) := setup a (tapes u).1

def exception := {z : Sample n | let pk := key a z.1; z.2 ∈ event pk config (compile pads (simulate fit pk z.1 m fuel s)) W}

theorem measured : MeasurableSet (exception fit pads m a fuel s W) := by
  have roots : Seen (fun z : Sample n => keyRoots a (tapes z.1).1) :=
    fun r => measurable_fst (WhirMultiDomains.shared.measurable.fst
      (WhirConcreteV13Setup.visible a r))
  refine branch roots (fun p z => z.2 ∈ event (trusted a p) config
    (compile pads (simulate fit (trusted a p) z.1 m fuel s)) W) ?_
  intro p
  let g := fun v => simulate fit (trusted a p) v m fuel s
  have eq : {z : Sample n | z.2 ∈ event (trusted a p) config (compile pads (g z.1)) W} =
      ⋃ i, test (trusted a p) pads i g (fun _ => none) W := by
    ext; simp [event,test]
  rw [eq]
  exact MeasurableSet.iUnion (fun i => visible fit _ pads i m fuel s _ W)

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalVisible
