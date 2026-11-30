import Paper7.NativeDfsActiveTicket
/-! An issued address comes from the running cursor and is retained
verbatim in the saved frame. The identifier is then unique by the
original screened-address bijection. -/
noncomputable section
namespace Paper7.NativeDfsActive
open NativeDfsControl.Files NativeDfsBudget NativeGraphLabels NativePhysicalSlots NativePhysicalSlots.Packing
open NativePhysicalSlots.File NativeDfsBudget.Masked.Runtime.Cursor

def Visit.yielded (v:Visit) (i:ℕ):Prop:=v.point.bank.after i (v.point.bank.issue:ℕ)=true
def Visit.betaWord (v:Visit) (i:ℕ):Word:=v.point.bank.bytes i

attribute [local irreducible] graphTag packets labels Frame.after Frame.bytes Frame.issue Frame.slots

theorem Ticket.issued (v:Visit) (pos:0<v.w) (i:ℕ) (hit:v.yielded i):
    ∃z:Ticket,z.visit=v ∧ z.address=v.betaWord i:=by
  let f:=v.point.bank
  obtain ⟨s,ss,live,len⟩:=(Masked.Runtime.Cursor.issued f i).mp hit
  obtain ⟨x,_,addr⟩:=Masked.Runtime.Cursor.address f i s ss live len
  let z:Ticket:=⟨v,pos,x⟩
  have nz:f.n+1=v.w:=Nat.sub_add_cancel pos
  have fixed:=congrArg (fun n:ℕ=>addressFile (labels f.tag) f.d (Original.address (symbols (labels f.tag) f.d) x.val) n.size) nz
  exact ⟨z,rfl,(addr.trans fixed).symm⟩
end Paper7.NativeDfsActive
#print axioms Paper7.NativeDfsActive.Ticket.issued
