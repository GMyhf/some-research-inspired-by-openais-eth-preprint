import Paper7.OrdinaryMenuProbeWriter

/-! Enumerate the actual ports of either vertex bank for an arbitrary
physically numbered target. All indices are obtained by prefix selection
on the test of the measured endpoint against the requested vertex. -/
noncomputable section
namespace Paper7.OrdinaryMenuProbe.PortProgram
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers NativePhysicalSlots
open OrdinaryMenuPublic
open scoped Classical
attribute [local irreducible] Prints Computes
variable {X : Type} (s : X→Files.Word) (q : X→Target)
abbrev Cases (b : Bool) := Target.Places q b
abbrev src (b : Bool) := Target.rawSites s q b
abbrev edgeFile := indexed s (fun x=>(q x).m)
def endpoint (b : Bool) (v : At (fun x=>(q x).m)) : ℕ := if b then
  ((q v.1).lefts.symm ((q v.1).N.left ((q v.1).edges v.2))).val
  else ((q v.1).rights.symm ((q v.1).N.right ((q v.1).edges v.2))).val
def hit (b : Bool) : (u:Cases q b)→Fin (q u.1).m→Bool := by
  cases b
  · exact fun u=>(q u.1).rightMask u.2
  · exact fun u=>(q u.1).leftMask u.2
private theorem at_name {A B : Type} {n : ℕ} (e : Fin n≃A) (f : B→A) (v : Fin n) (i : B) :
    f i=e v ↔ (e.symm (f i)).val=v.val := by
  constructor
  · rintro h
    rw [h,Equiv.symm_apply_apply]
  · intro h
    apply e.symm.injective
    rw [Equiv.symm_apply_apply]
    exact Fin.ext h
theorem actual (b : Bool) (u : Cases q b) (i : Fin (q u.1).m) :
    hit q b u i=decide (endpoint q b ⟨u.1,i⟩=u.2.val) := by
  cases b <;>exact decide_eq_decide.mpr (at_name _ _ _ _)
variable (size_ : Num s (fun x=>(q x).m))
  (ends : ∀b,Num (edgeFile s q) (endpoint q b))
include size_ in
theorem width (b : Bool) : Num (src s q b) (fun u=>(q u.1).m) :=
  (copy (src s q b)).first.then_ (size_.reindex Sigma.fst)
abbrev AtSlot (b : Bool) := At (fun u:Cases q b=>(q u.1).m)
abbrev slotFile (b : Bool) := indexed (src s q b) (fun u=>(q u.1).m)
include ends in
theorem flag (b : Bool) : Flag (slotFile s q b) (fun v:AtSlot q b=>hit q b v.1 v.2) := by
  let at_ := fun v:AtSlot q b=>(⟨v.1.1,v.2⟩:At (fun x=>(q x).m))
  let read := copy (slotFile s q b)
  have req : Prints (slotFile s q b) (edgeFile s q∘at_) := read.first.first.both read.second
  have pos := req.then_ ((ends b).reindex at_)
  exact (Capped.totalize (equals pos.computes read.first.second.computes)).congr
    (fun v=>congrArg (fun bit:Bool=>[bit]) (actual q b v.1 v.2).symm)
include size_ ends in
theorem bank (b : Bool) : Prints (src s q b) (fun u=>List.ofFn (hit q b u)) :=
  vector (src s q b) (fun u=>(q u.1).m) (hit q b) (width s q size_ b) (flag s q ends b)
def count (b : Bool) (u : Cases q b) := (slots (hit q b u)).length
include size_ ends in
theorem length_ (b : Bool) : Num (src s q b) (count q b) :=
  MaskFiles.cardinal (hit q b) (width s q size_ b) (bank s q size_ ends b)
abbrev Local (b : Bool) := At (count q b)
abbrev localSrc (b : Bool) := indexed (src s q b) (count q b)
def physical_ (b : Bool) (v : Local q b) := physical (hit q b v.1) v.2
include size_ ends in
theorem number (b : Bool) : Num (localSrc s q b) (fun v=>(physical_ q b v).val) := by
  let rd := copy (localSrc s q b)
  exact MaskFiles.locate (fun v:Local q b=>hit q b v.1)
    (rd.first.then_ ((width s q size_ b).reindex Sigma.fst))
    (rd.first.then_ ((bank s q size_ ends b).reindex Sigma.fst)) Sigma.snd rd.second
include size_ ends in
theorem arity (b : Bool) : Num (src s q b) (fun v=>(Target.site q b v).k) := by
  cases b
  · exact length_ s q size_ ends false
  · exact length_ s q size_ ends true
include size_ ends in
theorem pointer (b : Bool) : Num (Vertex.portSrc (src s q b) (Target.site q b))
    (fun v:Vertex.Port (Target.site q b)=>((Target.site q b v.1).ids v.2).val) := by
  cases b
  · exact number s q size_ ends false
  · let rd := copy (localSrc s q true)
    exact Capped.totalize (plus (rd.first.then_ ((width s q size_ true).reindex Sigma.fst)).computes
      (number s q size_ ends true).computes)

end Paper7.OrdinaryMenuProbe.PortProgram
#print axioms Paper7.OrdinaryMenuProbe.PortProgram.bank
#print axioms Paper7.OrdinaryMenuProbe.PortProgram.arity
#print axioms Paper7.OrdinaryMenuProbe.PortProgram.pointer
