import Paper7.NativeBooleanPackage
import Paper7.CircuitLanguageShortWitness
import Paper7.NativeBinaryMemory

/-! A standard binary file for the seven actual arithmetic-symbol
tracks, and its exact positions inside the existing verifier pair. -/
namespace Paper7.NativeBoolean.BinaryCode
open ReductionLanguages CircuitLanguages NativeBinary
open WordSimulation.MultiTape

def encode (xs : List Symbol) : Input:=
  ⟨xs.length*7,fun j=>let p:Fin xs.length×Fin 7:=finProdFinEquiv.symm j;digits (xs.get p.1) p.2⟩

def query (D : Description):=encode D.write

theorem encode_at (xs : List Symbol) (i : Fin xs.length) (h : Fin 7) :
    (encode xs).2 (finProdFinEquiv (i,h))=digits (xs.get i) h:=by
  simp only [encode,Equiv.symm_apply_apply]

theorem bits_encoded (xs : List Symbol) :
    Fields.bits (encode xs)=xs.flatMap (fun s=>List.ofFn (digits s)):=by
  unfold Fields.bits encode
  rw [List.ofFn_mul]
  have point (i : Fin xs.length) (h : Fin 7) :
      (let p:Fin xs.length×Fin 7:=finProdFinEquiv.symm ⟨i.val*7+h.val,by omega⟩;digits (xs.get p.1) p.2)=digits (xs.get i) h:=by
    have eq : (⟨i.val*7+h.val,by omega⟩ : Fin (xs.length*7))=finProdFinEquiv (i,h):=by
      apply Fin.ext
      simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
    rw [eq]
    change (encode xs).2 (finProdFinEquiv (i,h))=_
    exact encode_at xs i h
  simp only [point]
  rw [List.ofFn_comp' xs.get (fun s=>List.ofFn (digits s)),List.ofFn_get]
  exact List.flatMap_def.symm

def rawPair (x : Input) (y : Fin w→Bool):=memory (Fields.bits (pair x y))

theorem pair_at (x : Input) (y : Fin w→Bool) (i : Fin (pair x y).1) :
    rawPair x y i.val=(pair x y).2 i:=by
  have h:=memory_at (Fields.bits (pair x y)) ⟨i.val,by simpa only [Fields.bits,List.length_ofFn] using i.isLt⟩
  simpa only [rawPair,Fields.bits,List.get_eq_getElem,List.getElem_ofFn] using h

theorem pair_public (x : Input) (y : Fin w→Bool) (i : Fin x.1) :
    rawPair x y (x.1+1+i.val:ℕ)=x.2 i:=by
  let j:=Fin.natAdd (x.1+1) (Fin.castAdd w i)
  have h:=pair_at x y j
  simpa only [j,Fin.coe_natAdd,Fin.coe_castAdd,pair,Fin.addCases_right,Fin.append_left] using h

theorem pair_choice (x : Input) (y : Fin w→Bool) (i : Fin w) :
    rawPair x y (x.1+1+x.1+i.val:ℕ)=y i:=by
  let j:=Fin.natAdd (x.1+1) (Fin.natAdd x.1 i)
  have h:=pair_at x y j
  simpa only [j,Fin.coe_natAdd,pair,Fin.addCases_right,Fin.append_right,Nat.add_assoc] using h

theorem pair_prefix (x : Input) (y : Fin w→Bool) (i : ℕ) (hi : i<x.1) :
    rawPair x y i=true:=by
  let j:Fin (pair x y).1:=Fin.castAdd (x.1+w) (Fin.castSucc ⟨i,hi⟩)
  have h:=pair_at x y j
  simpa only [j,Fin.coe_castAdd,Fin.coe_castSucc,pair,Fin.addCases_left,Fin.snoc_castSucc] using h

theorem pair_boundary (x : Input) (y : Fin w→Bool) : rawPair x y x.1=false:=by
  let j:Fin (pair x y).1:=Fin.castAdd (x.1+w) (Fin.last x.1)
  have h:=pair_at x y j
  simpa only [j,Fin.coe_castAdd,Fin.val_last,pair,Fin.addCases_left,Fin.snoc_last] using h

#print axioms pair_choice
end Paper7.NativeBoolean.BinaryCode
