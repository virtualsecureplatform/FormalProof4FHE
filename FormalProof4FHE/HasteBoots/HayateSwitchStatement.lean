module
public import FormalProof4FHE.HasteBoots.HayateSwitchBinding

@[expose] public section
/-! Bind the public root, prepared weights and target vector into the initial transcript state. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

structure Statement where
  setup : Digest
  root : Digest
  mode : Mode
  weights : List Sextic
  values : List Sextic

namespace Statement

variable (H : Hash) (s : Statement)

def first := chain s.setup 0 (List.ofFn s.root)
def prior := H s.first
def state := H (absorb H (s.prior H) s.mode s.weights)
def last := chain (s.state H) 2 (fields s.values)
def start := H (s.last H)

def inputs := s.first :: s.last H :: trace H (s.prior H) s.mode s.weights

theorem binding (t : Statement)
    (safe : ¬Clash H (s.inputs H ++ t.inputs H)) (eq : s.start H = t.start H) : s = t := by
  have ends := no_clash safe (x := s.last H) (y := t.last H)
    (by simp [inputs]) (by simp [inputs]) eq
  obtain ⟨stateEq,_,valueEq⟩ := chain_inj ends
  have traceSafe : ¬ Clash H (trace H (s.prior H) s.mode s.weights ++
      trace H (t.prior H) t.mode t.weights) := by
    have sub : trace H (s.prior H) s.mode s.weights ++
        trace H (t.prior H) t.mode t.weights ⊆ s.inputs H ++ t.inputs H := by
      intro x hx
      rcases List.mem_append.mp hx with h|h <;> simp [inputs,h]
    rintro ⟨x,hx,y,hy,ne,e⟩
    exact safe ⟨_,sub hx,_,sub hy,ne,e⟩
  obtain ⟨prev,modeEq,weightsEq⟩ := Wire.binding H _ _ _ _ _ _ traceSafe stateEq
  have begins := no_clash safe (x := s.first) (y := t.first)
    (by simp [inputs]) (by simp [inputs]) prev
  obtain ⟨setupEq,_,rootEq⟩ := chain_inj begins
  have v := fields_inj valueEq
  have r := List.ofFn_injective rootEq
  cases s; cases t; congr

end Statement

theorem prepared_values (H : Hash) (mode : Mode) (xs : List Sextic) :
    (prepare H mode xs).values = xs := rfl

theorem reuse (H : Hash) (eight : List Input → List Digest)
    (lanes : ∀ xs, xs.length = 8 → eight xs = xs.map H)
    (state : Digest) (xs : List Sextic) :
    (parallel H eight xs).absorb state = absorb H state .chunked xs := by
  rw [prepare_eq H eight lanes]; rfl

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
