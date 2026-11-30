import Paper7.QuantumKernelLocalStage
import Paper7.QuantumKernelPackedWords

/-! Select the source stage of an internal row from its combined row
index. Opposite-color rows contain the true multiplicative unit. -/
noncomputable section
namespace Paper7.QuantumKernelInternal
open QuantumCyclotomic QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumLocalArchive
open QuantumKernelRequest QuantumKernelLayout QuantumKernelChronology QuantumKernelBits QuantumKernelPacked QuantumEndpointFile
open NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation PermissionBarePhysicalField
def base3 (r:Term k):=(Term.constant 3).times r
def candidate (row r:Term k):Rel k:=.and (.not (.pure_ (less row (base3 r)))) (.pure_ (less row ((base3 r).plus (.constant 3))))
def unit_ (P:Params k) (bra:Bool):Plan k:=oriented_ (W P) bra (canonical true (W P))
def body (P:Params k) (left bra:Bool) (row r:Term k):Plan k:=
  let b:=base3 r;let w:=W P
  let last_:Rel k:=.pure_ (.eq row (b.plus (.constant 2)))
  if left then switch last_ (oriented_ w bra (QuantumKernelLocalStage.gate P r bra)) (unit_ P bra)
    else switch last_ (unit_ P bra) (switch (.pure_ (.eq row b))
      (oriented_ w bra (QuantumKernelLocalStage.segment P r false bra))
      (oriented_ w bra (QuantumKernelLocalStage.segment P r true bra)))
def plan (P:Params k) (left bra:Bool) (row:Term k):Plan k:=
  select_ (candidate row.up index) (body (up P) left bra row.up index)
theorem candidate_ (row:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C j:ℕ):
    (candidate row.up index).holds (extend v j) m C↔j=row.eval v/3:=by
  simp only [candidate,base3,Rel.holds,less_,Term.plus,Term.times_value,Term.eval,Bin.eval,Term.lifted,index_value];omega
theorem gates {gs:List (Gate n)} (e:Event gs r) (x z:Basis n) (n_:Fin (list_ gs x z).length) (at_:n_.val=3*r+2):
    (list_ gs x z)[n_.val]=Tensor.gate r e.op:=by
  obtain ⟨p,s,i,j,h,g,shape,ran⟩:=e;subst gs;subst r
  have found:=(slots_ p s x z i j h g).1
  change (list_ _ x z)[3*stages p+2]?=some _ at found
  rw [←at_,List.getElem?_eq_getElem n_.isLt] at found;exact Option.some.inj found
theorem segments {gs:List (Gate n)} (e:Event gs r) (x z:Basis n) (n_:Fin (list_ gs x z).length) (s:Bool) (at_:n_.val=slot r s):
    let F:=(prepared e.firstPart x).2;(list_ gs x z)[n_.val]=Tensor.segment (F.start (e.u s)) (.port (port_ r s false)) (F.mat (e.u s)):=by
  obtain ⟨p,q,i,j,h,g,shape,ran⟩:=e;subst gs;subst r
  have found:=(slots_ p q x z i j h g).2 s
  change (list_ _ x z)[slot (stages p) s]?=some _ at found
  rw [←at_,List.getElem?_eq_getElem n_.isLt] at found;exact Option.some.inj found
theorem unit_value (P:Params k) (bra:Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (C U:ℕ) (fee:(W P).eval v≤U):
    text_ U m C (unit_ P bra) v=(normal ((W P).eval v) bra one).packet:=
  normal_ _ _ _ _ _ _ _ _ fee (canonical_ _ _ _ _ _ _ fee)
#print axioms segments
end Paper7.QuantumKernelInternal
end
