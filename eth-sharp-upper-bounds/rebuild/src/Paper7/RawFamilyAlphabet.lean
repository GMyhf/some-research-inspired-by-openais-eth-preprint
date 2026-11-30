import Paper7.DNNFOriginalPublicRawMeasure
import Paper7.WordMultiTapeLastPass

/-! Fixed finite input symbols for public unary dimensions and a raw
Boolean payload. The dimension bound is on the fixed number of
parameters, not on their runtime values. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.RawFamily
open Streaming

inductive Token (k : ℕ) where
  | parameter (index : Fin k)
  | payload (value : Bool)
  | end_
  deriving DecidableEq

def encode (hk : k≤252):Option (Token k)→Fin 256
  | none=>0
  | some (.parameter i)=>⟨i.val+1,by have:=i.isLt;omega⟩
  | some (.payload false)=>⟨k+1,by omega⟩
  | some (.payload true)=>⟨k+2,by omega⟩
  | some .end_=>⟨k+3,by omega⟩

def decode (k : ℕ) (z : Fin 256):Option (Token k):=
  if h:0<z.val ∧ z.val≤k then some (.parameter ⟨z.val-1,by omega⟩)
  else if z.val=k+1 then some (.payload false)
  else if z.val=k+2 then some (.payload true)
  else if z.val=k+3 then some .end_ else none

theorem decoded (hk : k≤252) (x : Option (Token k)):decode k (encode hk x)=x:=by
  cases x with
  | none=>simp [decode,encode]
  | some t=>cases t with
    | parameter i=>
      have h:0 < i.val+1 ∧ i.val+1≤k:=by have:=i.isLt;omega
      simp [decode,encode,h]
    | payload b=>cases b <;>simp [decode,encode]
    | end_=>simp [decode,encode]

def alphabet (hk : k≤252):Alphabet (Option (Token k)) 8:=
  DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.number (encode hk) (decode k) (decoded hk)

def tokens (k : ℕ):List (Token k):=(List.finRange k).map Token.parameter++[.payload false,.payload true,.end_]

theorem listed (x : Token k):x∈tokens k:=by
  cases x with
  | parameter i=>simp [tokens]
  | payload b=>cases b <;>simp [tokens]
  | end_=>simp [tokens]

def bits (f : Token k→Stmt Z h):=Nat.clog 2 (((tokens k).map (fun i=>(f i).size)).sum+1)
theorem fit (f : Token k→Stmt Z h) (i : Token k):(f i).size<2^bits f:=by
  have mem : (f i).size∈(tokens k).map (fun j=>(f j).size):=List.mem_map.mpr ⟨i,listed i,rfl⟩
  exact (Nat.lt_succ_of_le (List.single_le_sum (fun n _=>Nat.zero_le n) _ mem)).trans_le
    (Nat.le_pow_clog (by decide) _)

#print axioms decoded
#print axioms fit
end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.RawFamily
