module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionExtension
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionExtensionCode
open NativeFields (Goldilocks)
open WhirGoldFour (K basis)
open WhirPulled (lift)
open WhirCosetEvaluation (value domain addr)
open WhirMultiProof (Quartic ext)
open WhirMainInner (generator)
open WhirClaimWords (encode)
open WhirHonestCompleteResponse (config)
open WhirLogSelection (Case)
open WhirConcreteV13Profile (aux)
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
noncomputable section

open WhirHonestRootProgram (program computed)
open WhirNativeFractionRootMeter (meter levels hash_meter)
open WhirNativeFractionExtension (generators)
open WhirHonestChain (Setup)
open WhirHonestPostChain (root finalRoot)
open WhirHonestShift (table)

def code (b k d : ℕ) (a : ℕ → K) (i : ℕ) (j : Fin (2^k)) : Quartic :=
  if h : i < 2^b then
    encode (value d a (domain (generator (b+k)) (b+k) (addr (b := b) ⟨i,h⟩ j))) (fun _ => false)
  else 0

def commit (b k d r : ℕ) (a : ℕ → K) :=
  program (fun i => ext aux r i) (code b k d a) b

variable (c : Case) (ref : WhirForkPath.Public c.n c.m c.k)
local notation "A" => config c ref

/-- The same encoder serves all three commitments, including the
last codeword with a different blowup and symbol count. -/
theorem schedules (s : Setup) (ctx : s.inst.commitments.ctx = aux) (a : ℕ → K) :
    root s (A).second 1 a = commit 13 3 13 1 a ∧
    root s (A).third 2 a = commit 12 3 10 2 a ∧
    finalRoot A s a = commit 13 1 7 3 a := by
  obtain ⟨f,g,h⟩ := generators c ref
  unfold root finalRoot
  rw [ctx]
  exact ⟨by unfold table; rw [f]; rfl,by unfold table; rw [g]; rfl,by rw [h]; rfl⟩

theorem extensionWidth (ctx : Digest) (r i n : ℕ) (v : Fin n → Quartic) :
    (ext ctx r i v).length = 88+40*n := by
  simp only [ext,WhirMultiProof.header,List.length_append,List.length_ofFn,
    TranscriptFrame.littleEndian_length,WhirMultiProof.array_len _ WhirMultiProof.quartic_len]
  rw [mul_comm 40]
  rfl

def fee (b k : ℕ) (f : ℕ → ℕ) :=
  2^b * f (88+40*2^k) + (2^b-1)*f 134

theorem measure (w : World) (f : ℕ → ℕ) (b k d r : ℕ) (a : ℕ → K) :
    meter w f (commit b k d r a) = fee b k f := by
  unfold commit program fee
  apply levels w f b 0 _ (f (88+40*2^k))
  intro i
  rw [hash_meter,extensionWidth]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionExtensionCode
