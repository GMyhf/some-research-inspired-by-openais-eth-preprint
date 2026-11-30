import Paper7.OrdinaryMenuCountCodecIdentity

/-! The count postprocessor on its entire ordinary raw-word domain.
The canonical field of every little-endian string is the field of its
unsigned residue, including overflow presentations and the empty word. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.CountFields.Codec
open NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation

theorem residue (w n:ℕ):reference w (n%2^w)=reference w n :=
  (NativeBinary.low_digits w (n%2^w)).symm.trans ((NativeBinary.low_mod w n).trans (NativeBinary.low_digits w n))

theorem modulo_words {X:Type} (w n:X→ℕ):
    Prints (fun x=>reference (w x) (n x)) (fun x=>Fields.natField (n x%2^w x)) := by
  let s:=fun x=>reference (w x) (n x)
  have same:Prints s (fun x=>reference (w x) (n x%2^w x)):=
    (copy s).congr (fun x=>(residue (w x) (n x)).symm)
  exact same.then_ (all_widths w (fun x=>n x%2^w x) (fun x=>Nat.mod_lt _ (Nat.two_pow_pos _)))

def unsigned (bs:List Bool):ℕ:=(BitVec.ofBoolListLE bs).toNat

theorem every_word (bs:List Bool):reference bs.length (unsigned bs)=bs := by
  have bits : (fun i:Fin bs.length=>(unsigned bs).testBit i.val)=(fun i:Fin bs.length=>bs.get i):=by
    funext i
    change (BitVec.ofBoolListLE bs).getLsbD i.val=bs.get i
    rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt]
    rfl
  exact (congrArg List.ofFn bits).trans (List.ofFn_get bs)

theorem all_words:Prints (id:List Bool→List Bool) (fun bs=>Fields.natField (unsigned bs)):=by
  have same:Prints (id:List Bool→List Bool) (fun bs=>reference bs.length (unsigned bs)):=
    (copy id).congr (fun bs=>(every_word bs).symm)
  exact same.then_ (all_widths List.length unsigned (fun bs=>(BitVec.ofBoolListLE bs).isLt))

#print axioms residue
#print axioms modulo_words
#print axioms every_word
#print axioms all_words
end Paper7.OrdinaryMenuPublic.CountFields.Codec
