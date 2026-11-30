import Paper7.AlgebraPermissionPairProtocol
import Paper7.AlgebraNativePortReceiver

/-! The sender reads the actual selected physical pins on its half. The
receiver takes exactly that one canonical word and the wires available on
its own half. Both the decision and the full count are original CNF values. -/
namespace Paper7.PermissionPairPhysical
open CopyCuts SwitchDigitCNF NativePortGrid WordSimulation PermissionPairPacking PermissionPairCircuit
open BinaryPanel (enc)
open scoped Classical
noncomputable section
variable {N K k m:ℕ} (large:2≤N) (fit:4*k≤N) (σ:Equiv.Perm (Fin N))
  (pick:Fin k→Bool→Fin 3) (rep:Edge N→Fin K) (cut:Port N K→Bool) (ι:Fin m↪Fin k)
  (cross:∀i,cut (pin large fit σ pick rep (ι i) false)≠cut (pin large fit σ pick rep (ι i) true))

def which (owner:Bool) (i:Fin m):Bool:=if cut (pin large fit σ pick rep (ι i) false)=owner then false else true

include cross in
theorem belongs (owner:Bool) (i:Fin m):cut (pin large fit σ pick rep (ι i) (which large fit σ pick rep cut ι owner i))=owner:=by
  have diff:=cross i
  cases left:cut (pin large fit σ pick rep (ι i) false) <;> cases r:cut (pin large fit σ pick rep (ι i) true) <;>
    cases owner <;> simp_all [which]

def actual (owner:Bool) (i:Fin m):{p:Port N K // cut p=owner}:=
  ⟨pin large fit σ pick rep (ι i) (which large fit σ pick rep cut ι owner i),belongs large fit σ pick rep cut ι cross owner i⟩

theorem read_half (owner:Bool) (x:Fin m→Bool) (i:Fin m):
    half large fit σ pick rep cut ι owner x (actual large fit σ pick rep cut ι cross owner i)=if owner then !(x i) else x i:=by
  unfold half grid actual
  rw [exposes,signs_at,belongs large fit σ pick rep cut ι cross]

def sender (x:Side cut false):ℕ:=pack (fun i=>x (actual large fit σ pick rep cut ι cross false i))

def receiver (hm:0<m) (d:Bool):Block ((Fin m) ⊕ {p:Port N K // cut p=true}) (Fin (m+1)):=
  .seq (.wire (Sum.map id (actual large fit σ pick rep cut ι cross true))) (PermissionPairProtocol.program m (blockLength m) (m+1) (positive hm) d)

theorem cost (hm:0<m) (d:Bool):
    (receiver large fit σ pick rep cut ι cross hm d).gates≤PermissionPairProtocol.polynomial m:=by
  simpa only [receiver,Block.gates,zero_add] using PermissionPairProtocol.cost hm d

theorem physical (hm:0<m) (root:Fin N) (d:Bool) (x y:Fin m→Bool):
    let left:=half large fit σ pick rep cut ι false x
    let right:=half large fit σ pick rep cut ι true y
    let wire:=sender large fit σ pick rep cut ι cross left
    wire<2^m ∧ (receiver large fit σ pick rep cut ι cross hm d).run (Sum.elim (enc m wire) right)=
      enc (m+1) (answer root d (fill cut left right)) ∧ answer root d (fill cut left right)<2^(m+1):=by
  let left:=half large fit σ pick rep cut ι false x
  let right:=half large fit σ pick rep cut ι true y
  let msg:=sender large fit σ pick rep cut ι cross left
  have sx (i:Fin m):left (actual large fit σ pick rep cut ι cross false i)=x i:=read_half large fit σ pick rep cut ι cross false x i
  have sy (i:Fin m):right (actual large fit σ pick rep cut ι cross true i)=!(y i):=read_half large fit σ pick rep cut ι cross true y i
  have message:msg=pack x:=congrArg pack (funext sx)
  have wire:enc m (msg:ℤ)=x:=by funext i;rw [message,wordBit,bit,dif_pos i.isLt]
  have in_: (Sum.elim (enc m (msg:ℤ)) right) ∘ Sum.map id (actual large fit σ pick rep cut ι cross true)=Sum.elim x (fun i=>!(y i)):=by
    funext b;cases b with
    | inl i=>exact congrFun wire i
    | inr i=>exact sy i
  have value_:answer root d (fill cut left right)=∏i,value d (x i) (!(y i)):=by
    rw [show fill cut left right=grid large fit σ pick rep cut ι x y from assembly ..,answer,count large fit σ pick rep root cut ι cross,PermissionPairCircuit.sample]
  change msg<2^m ∧ _ ∧ answer root d (fill cut left right)<2^(m+1)
  refine ⟨by rw [message];exact bounded x,?_,by rw [value_];exact fits d x (fun i=>!(y i))⟩
  change (PermissionPairProtocol.program _ _ _ _ _).run ((Sum.elim (enc m (msg:ℤ)) right) ∘ Sum.map id _)=_
  rw [in_,PermissionPairProtocol.run,value_]

#print axioms cost
#print axioms physical
end
end Paper7.PermissionPairPhysical
