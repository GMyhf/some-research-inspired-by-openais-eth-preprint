import Paper7.WordMultiTapeMaskedBlock

/-! The output contract records the actual three head positions and each
written bit of a finite file. Its parameters keep large composed circuits
outside the equality transports for finite string indices. -/
namespace Paper7.WordSimulation.MultiTape.Flat

def Printed (code : List Guarded.Cmd) (mem : ℤ→Bool) (bs : List Bool) : Prop :=
  let C:=run Guarded.machine (Guarded.config (Guarded.tape code) (Interpreter.fresh mem)) code.length
  C.head 0=code.length ∧ C.head 1=0 ∧ C.head 2=bs.length ∧
    ∀j : Fin bs.length,C.tape 2 j.val 0=bs.get j

theorem print_as {I O : Type} (c : Block I O) (p : I→Sig) (b : ℕ) (fit : ∀i,(p i).cell<b)
    (P : List (O×O)) (mem : ℤ→Bool) (v : I→Bool) (bs : List Bool)
    (read : (fun i=>sample mem (p i))=v) (out : outputBits P (c.run v)=bs) :
    Printed (masked c p b P) mem bs := by
  subst v bs
  exact masked_value c p b fit P mem

end Paper7.WordSimulation.MultiTape.Flat
#print axioms Paper7.WordSimulation.MultiTape.Flat.print_as
