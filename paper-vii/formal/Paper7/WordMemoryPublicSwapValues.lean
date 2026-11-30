import Paper7.WordMemoryPublicAuxiliaryOrder
import Paper7.WordMemoryPublicSwapTemplate

/-! The public gate vector of a compare/exchange depends only on its
two input words, while preserving the values of shared, signed gates. -/
namespace Paper7.WordSimulation.Bitonic.PublicTrace
open GateClauses

def muxBits (c t e : Bool):List Bool:=[c&&t,!c&&e,(c&&t)||(!c&&e)]
theorem mux_bits {I : Type} (c t e : I) (v : I → Bool):GateClauses.values (Block.mux c t e) v=muxBits (v c) (v t) (v e):=rfl

def muxWord (c : Bool) (t e : Fin w → Bool):List Bool:=
  (List.ofFn (fun i=>muxBits c (t i) (e i))).flatten

theorem mux_word {I : Type} (c : I) (t e : Fin w → I) (v : I → Bool):
    GateClauses.values (Block.muxVector c t e) v=muxWord (v c) (v ∘ t) (v ∘ e):=by
  simp only [Block.muxVector,vector_values,mux_bits,muxWord,Function.comp_apply]

def compareBits (t e : Fin w → Bool):List Bool:=
  List.ofFn (aigValue (PublicAIG.original w).aig (Fin.addCases t e))

theorem compare_bits {I : Type} (l r : Fin w → I) (v : I → Bool):
    GateClauses.values (Extra.compare l r) v=compareBits (v ∘ l) (v ∘ r):=by
  have inputs:v ∘ Fin.addCases l r=Fin.addCases (v ∘ l) (v ∘ r):=by
    funext i;refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · rw [Function.comp_apply,Fin.addCases_left,Fin.addCases_left];rfl
    · rw [Function.comp_apply,Fin.addCases_right,Fin.addCases_right];rfl
  change List.ofFn (aigValue (PublicAIG.original w).aig (v ∘ Fin.addCases l r))=_
  rw [inputs];rfl

def wordValues (t e : Fin w → Bool):List Bool:=
  let c:=BitVec.ult (bitWord t) (bitWord e)
  compareBits t e++(muxWord c t e++muxWord c e t)

theorem swap_values {I : Type} (l r : Fin w → I) (v : I → Bool):
    GateClauses.values (swap l r) v=wordValues (v ∘ l) (v ∘ r):=by
  rw [swap,values_thread,values_project,GateClauses.values,compare_bits,mux_word,mux_word]
  simp only [Sum.elim_inr,Extra.compare_correct,wordValues];rfl

def pairValues (x y : Fin (2^w)):=wordValues (bits (BitVec.ofFin x)) (bits (BitVec.ofFin y))

end Paper7.WordSimulation.Bitonic.PublicTrace
#print axioms Paper7.WordSimulation.Bitonic.PublicTrace.swap_values
