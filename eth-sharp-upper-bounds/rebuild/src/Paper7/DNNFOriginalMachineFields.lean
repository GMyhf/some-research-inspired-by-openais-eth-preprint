import Paper7.DNNFOriginalMachineAddress

/-! A value-independent descriptor for each possible output field of the
actual DAG file. The template includes the public header, all potential
gate fields and root digits with exactly their original enable/data pairs. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
open OrdinarySource OrdinaryFile OrdinaryFile.Writer BitStream WordSimulation

def allRows (a : ℕ) : (g : ℕ)→((i : Fin g)→Slot a i.val×Bool→X)→List (X×X)
  | 0,_=>[]
  | g+1,w=>allRows a g (fun i=>w i.castSucc)++
    (slots a g).map (fun s=>(w (Fin.last g) (s,false),w (Fin.last g) (s,true)))

theorem allRows_map (a g : ℕ) (w : (i : Fin g)→Slot a i.val×Bool→X) (v : X→Bool) :
    (allRows a g w).map (Prod.map v v)=packRows a g (fun i=>v ∘ w i) := by
  induction g with
  | zero=>rfl
  | succ g ih=>
    rw [allRows,List.map_append,ih,packRows]
    simp only [List.map_map,packet]
    rfl

theorem allRows_length (a g : ℕ) (w : (i : Fin g)→Slot a i.val×Bool→X) :
    (allRows a g w).length≤g*(3+a+2*addressWidth g) := by
  induction g with
  | zero=>simp [allRows]
  | succ g ih=>
    rw [allRows,List.length_append,List.length_map,Nat.succ_mul g]
    have len : (slots a g).length=3+a+2*addressWidth g:=by simpa [packet] using packet_size (A := a) (n := g) (fun _=>false)
    have top : 3+a+2*addressWidth g≤3+a+2*addressWidth (g+1) := by have h : addressWidth g≤addressWidth (g+1):=width_mono (Nat.le_succ g);omega
    rw [len]
    exact Nat.add_le_add ((ih _).trans (Nat.mul_le_mul_left g top)) top

abbrev Ref (a g : ℕ) := Bool ⊕ WriteBus a g

def descriptors (a g : ℕ) : List (Ref a g×Ref a g) :=
  (header.bits g).map (fun b=>(.inl true,.inl b))++
  allRows a g (fun i p=>.inr (.inl ⟨i,p⟩))++
  List.ofFn (fun i : Fin (addressWidth g)=>(.inl true,.inr (.inr i)))

theorem descriptors_value (a g : ℕ) (w : WriteBus a g→Bool) :
    (descriptors a g).map (Prod.map (Sum.elim id w) (Sum.elim id w))=pack a g w := by
  simp only [descriptors,List.map_append,List.map_map,allRows_map,pack,enable,List.map_ofFn]
  rfl

theorem descriptors_length (a g : ℕ) : (descriptors a g).length≤bitsBound g a := by
  have h:=allRows_length a g (fun i p=>(Sum.inr (.inl ⟨i,p⟩) : Ref a g))
  simp only [descriptors,List.length_append,List.length_map,Codec.bit_length,List.length_ofFn]
  change 2*addressWidth (g+1)+1+_+_≤_
  unfold bitsBound
  omega

def withConstants (c : Block I O) : Block I (Bool⊕O) :=
  (Block.fork (Block.fork (.constant false) (.constant true)) c).project
    (Sum.elim (fun b=>.inl (if b then .inr () else .inl ())) Sum.inr)

theorem withConstants_value (c : Block I O) (v : I→Bool) :
    (withConstants c).run v=Sum.elim id (c.run v) := by
  funext r
  rcases r with (_|_)|j <;> rfl

theorem withConstants_cost (c : Block I O) : (withConstants c).gates=2+c.gates := by simp [withConstants,Block.gates]

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.descriptors_value
