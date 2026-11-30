import Paper7.AlgebraPermissionExposedBitQueries
import Paper7.CountingBitCost

/-! Expanding the shared native operand at every bit address costs a
quadratic number of transmitted bits in the actual emitted query
stream. Every such canonical address decodes its complete operand. -/
namespace Paper7.PermissionExposedBitCost
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedDoubleWire PermissionExposedNamedIncidence
  PermissionExposedGeometry PermissionTransferRank PermissionExposedBitQueries
  CircuitLanguages Relativized ReductionLanguages
open scoped Classical

theorem word_length (xs:List Bool):(PermissionExposedQueryWire.word xs).length=2*xs.length+1:=by
  have h:(xs.flatMap (fun b=>[true,b])).length=2*xs.length:=by
    induction xs with
    | nil=>rfl
    | cons x xs ih=>simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih];omega
  simp only [PermissionExposedQueryWire.word,List.length_append,h,List.length_cons,List.length_nil]

theorem wire_length (a b:List Bool):(wire (a,b)).length=(2*a.length+1)+(2*b.length+1):=by
  simp only [wire,List.length_append,word_length]

def word_ (a b:List Bool):Input:=Fields.word (wire (a,b))
def addresses (a b:List Bool) (k:ℕ):=(List.range k).map fun i=>CountBits.address (word_ a b) i

theorem decoded (a b:List Bool) (k:ℕ):
    (addresses a b k).map CountBits.decode=(List.range k).map (fun i=>some (i,word_ a b)):=by
  simp only [addresses,List.map_map,Function.comp_def,CountBits.decoded]
theorem one (a b:List Bool) (N:ℕ) (menu:List Bool):
    let B:=(wire (a,PermissionExposedBitPacket.frame b (N+1) menu)).length
    (word_ a b).1≤B ∧ N≤B:=by
  dsimp only [word_,Fields.word]
  simp only [wire_length,PermissionExposedBitPacket.frame,List.length_append,PermissionExposedEnvelopeFields.delim_len]
  omega
theorem sizes (x:Input) (B k:ℕ) (file:x.1≤B) (cap:k≤B):
    ((List.range k).flatMap (CountBits.address x)).length≤k*(6*B+8):=by
  induction k with
  | zero=>simp
  | succ k ih=>
    have seen:=ih (by omega)
    have width:Fields.width k≤B+1:=Nat.add_le_add_right ((Nat.log2_le_self k).trans (by omega)) 1
    rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,CountBits.length,Nat.succ_mul k (6*B+8)]
    omega

variable {n:ℕ} (F:CNF (Fin n)) (small:∀v,Fintype.card (Fiber F v)≤3) (three:∀c∈F,c.length≤3)
local notation "h" => Fintype.card (Position F)
noncomputable def expanded (u:Sample h) (p P dt:ℕ):List Bool:=
  let r:=PermissionExposedNativeQueries.sample_ F small three u
  (addresses r.1 r.2 (PermissionExposedRun.precision (core F u) p P dt)).flatten

theorem source_fee (u:Sample h) (p P dt:ℕ):
    let B:=(wire (PermissionExposedBitQueries.item F small three u p P dt)).length
    (expanded F small three u p P dt).length≤B*(6*B+8):=by
  let G:=core F u;let a:=PermissionExposedNativeQueries.signedFile F small three u
  let b:=PermissionExposedNativeHost.record G (PermissionExposedNamedIncidence.small F small u) (narrow F three u)
  let k:=PermissionExposedRun.precision G p P dt;let N:=(PermissionExposedBitSlots.upper p P dt).eval (PermissionBareLayoutContinuation.env G)
  let B:=(wire (PermissionExposedBitQueries.item F small three u p P dt)).length
  have help:(word_ a b).1≤B ∧ N≤B:=one a b N (PermissionExposedBitSlots.menu G p P dt)
  have lim:k≤B:=((PermissionExposedBitSlots.real_price G p P dt).2).trans help.2
  have bound:=sizes (word_ a b) B k help.1 lim
  change (((List.range k).map (CountBits.address (word_ a b))).flatten).length≤B*(6*B+8)
  rw [←List.flatMap_def]
  exact bound.trans (Nat.mul_le_mul_right _ lim)

#print axioms source_fee
#print axioms decoded
end Paper7.PermissionExposedBitCost
