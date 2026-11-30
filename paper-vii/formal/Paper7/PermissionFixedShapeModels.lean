import Paper7.PermissionFixedShapeCircuit
import Paper7.PermissionFixedPrefixPins
import Paper7.PermissionFixedPhaseCloning

/-! The ordinary program and instance bits become unary literal signs.
The graph with four equal-sized gate clauses per instruction and its
regular variable copies preserve exactly the original witness count. -/
namespace Paper7.PermissionFixedShapeModels
open SharedCircuit DefinitionalCNF PermissionFixedShapeCircuit PermissionFixedProgramBytes
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages.Preparation
open scoped Classical
def headCount (a w:ℕ):=((a+w+1)*UniversalCodec.width (a+w))+a
def allSlots (a w:ℕ):headCount a w+w=inputs_.eval (v (a+w)):=by rw [input_size];unfold headCount size_;omega
def headBits {a w:ℕ} (p:Program (BoolGate (Fin (a+w))) (a+w)) (o:Fin (a+w)) (x:Fin a→Bool):Fin (headCount a w)→Bool:=
  Fin.append (fun j:Fin ((a+w+1)*UniversalCodec.width (a+w))=>let ij:=finProdFinEquiv.symm j;UniversalOutput.description p o ij.1.val ij.2) x
def split_ (a w:ℕ):=finCongr (allSlots a w)
def zero_ (a w:ℕ) (o:Fin (a+w)):Fin (inputs_.eval (v (a+w))):=⟨0,by rw [input_size];unfold size_;have:=o.isLt;omega⟩
def four (C e a w:ℕ) (o:Fin (a+w)):=PermissionFixedBinaryRows.circuit (zero_ a w o) (named C e (a+w))
def rows_ (C e:ℕ) {a w:ℕ} (p:Program (BoolGate (Fin (a+w))) (a+w)) (o:Fin (a+w)) (x:Fin a→Bool):=
  PermissionFixedPrefixPins.core (four C e a w o) (split_ a w) (headBits p o x)
def numeric (C e:ℕ) {a w:ℕ} (p:Program (BoolGate (Fin (a+w))) (a+w)) (o:Fin (a+w)) (x:Fin a→Bool):=
  rename finSumFinEquiv (rows_ C e p o x)
theorem data_ {a w:ℕ} (p:Program (BoolGate (Fin (a+w))) (a+w)) (o:Fin (a+w)) (x:Fin a→Bool) (y:Fin w→Bool):
    PermissionFixedPrefixPins.assignment (split_ a w) (headBits p o x) y=ports p o (Fin.append x y):=by
  apply List.ofFn_inj.mp
  have left_:List.ofFn (PermissionFixedPrefixPins.assignment (split_ a w) (headBits p o x) y)=List.ofFn (Fin.append (headBits p o x) y):=
    (List.ofFn_congr (allSlots a w) (Fin.append (headBits p o x) y)).symm
  rw [left_,real_ports,List.ofFn_fin_append,headBits,List.ofFn_fin_append,actual,PermissionFixedProgramBytes.file,List.ofFn_fin_append,List.append_assoc];rfl
theorem original:∃C e:ℕ,∀(a w:ℕ) (p:Program (BoolGate (Fin (a+w))) (a+w)) (o:Fin (a+w)) (x:Fin a→Bool),
    let F:=numeric C e p o x
    Nat.card {z//Holds (PermissionFixedPhaseCloning.formula F) z}=Nat.card {y:Fin w→Bool//p.run (BoolGate.interpret (Fin.append x y)) o=true}:=by
  obtain ⟨C,e,accept⟩:=PermissionFixedShapeCircuit.original
  refine ⟨C,e,?_⟩;intro a w p o x
  let c:=four C e a w o;let z:=headBits p o x;let E:=split_ a w;let F:=numeric C e p o x
  have back:{f //Holds F f}≃{g//Holds (rows_ C e p o x) g}:=
    Equiv.subtypeEquiv (finSumFinEquiv.symm.arrowCongr (Equiv.refl Bool)) (fun _=>holds_rename ..)
  refine (PermissionFixedPhaseCloning.count_ F).trans ((Nat.card_congr back).trans ((Nat.card_congr (PermissionFixedPrefixPins.models c E z)).trans ?_))
  apply Nat.card_congr;apply Equiv.subtypeEquivRight;intro y
  rw [show PermissionFixedPrefixPins.assignment E z y=ports p o (Fin.append x y) from data_ p o x y]
  exact (congrArg (·=true) ((PermissionFixedBinaryRows.value (zero_ a w o) (named C e (a+w)) _).trans (accept _ p o _))).to_iff

#print axioms original
end Paper7.PermissionFixedShapeModels
