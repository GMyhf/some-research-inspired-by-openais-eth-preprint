import Paper7.UniversalPinned
import Paper7.TruthPartialPins

/-! One bounded interpreter shape keeps the description and instance
bits in unary literal signs, and leaves exactly the prescribed witness
coordinates free. This preserves witness multiplicities. -/
namespace Paper7.PermissionFixedInterpreter
open SharedCircuit TruthComposition DefinitionalCNF UniversalExecution
open scoped Classical
def gate (f:I→J) {t:ℕ}:TruthCNF.Gate I t→TruthCNF.Gate J t
  | .input i=>.input (f i)
  | .constant b=>.constant b
  | .binary op i j=>.binary op i j
def remap (f:I→J):{t:ℕ}→Program (TruthCNF.Gate I) t→Program (TruthCNF.Gate J) t
  | _,.empty=>.empty
  | _,.push p g=>.push (remap f p) (gate f g)
theorem values (f:I→J) {t:ℕ} (p:Program (TruthCNF.Gate I) t) (z:J→Bool):
    (remap f p).run (TruthCNF.Gate.value z)=p.run (TruthCNF.Gate.value (z∘f)):=by
  induction p with
  | empty=>rfl
  | push p g ih=>simp only [remap,Program.run,ih];cases g <;> rfl

abbrev Desc (s:ℕ):=Fin (s+1)×Fin (UniversalCodec.width s)
abbrev Public (a w:ℕ):=Desc (a+w)⊕Fin a
def names (a w:ℕ):UniversalExecution.Input (a+w)→Public a w⊕Fin w
  | .inl j=>.inl (.inl j)
  | .inr i=>Fin.addCases (fun j=>Sum.inl (Sum.inr j)) Sum.inr i
def circuit (a w:ℕ):Circuit (Public a w⊕Fin w):=let C:=UniversalOutput.verifier (a+w)
  ⟨C.length,remap (names a w) C.body,C.output⟩
def pins {a w:ℕ} (p:Program (BoolGate (Fin (a+w))) (a+w)) (o:Fin (a+w)) (x:Fin a→Bool):Public a w→Bool:=
  Sum.elim (fun i=>UniversalOutput.description p o i.1.val i.2) x
def accepted {a w:ℕ} (p:Program (BoolGate (Fin (a+w))) (a+w)) (o:Fin (a+w)) (x:Fin a→Bool) (y:Fin w→Bool):Bool:=
  p.run (BoolGate.interpret (Fin.append x y)) o

theorem evaluation {a w:ℕ} (p:Program (BoolGate (Fin (a+w))) (a+w)) (o:Fin (a+w)) (x:Fin a→Bool) (y:Fin w→Bool):
    (circuit a w).eval (Sum.elim (pins p o x) y)=accepted p o x y:=by
  have data:Sum.elim (pins p o x) y∘names a w=UniversalSemantics.assignment (UniversalOutput.description p o) (Fin.append x y):=by
    funext q;rcases q with j|j
    · rfl
    · refine Fin.addCases (fun i=>?_) (fun i=>?_) j
      · simp only [Function.comp_apply,names,Fin.addCases_left,pins,Sum.elim_inl,Sum.elim_inr,UniversalSemantics.assignment,Fin.append_left]
      · simp only [Function.comp_apply,names,Fin.addCases_right,Sum.elim_inr,UniversalSemantics.assignment,Fin.append_right]
  unfold circuit Circuit.eval;rw [values,data];exact UniversalOutput.correct p o (Fin.append x y)

noncomputable def file (a w:ℕ) (z:Public a w→Bool):=TruthPartialPins.formula (circuit a w) z
theorem exact_count {a w:ℕ} (p:Program (BoolGate (Fin (a+w))) (a+w)) (o:Fin (a+w)) (x:Fin a→Bool):
    Nat.card {z //Holds (file a w (pins p o x)) z}=Nat.card {y:Fin w→Bool // accepted p o x y=true}:=by
  rw [file,TruthPartialPins.exact_count];exact Nat.card_congr (Equiv.subtypeEquivRight (fun y=>by rw [evaluation]))
def shape (F:CNF I):List (List I):=F.map (fun C=>C.map Prod.fst)
theorem same_shape (a w:ℕ) (z z':Public a w→Bool):shape (file a w z)=shape (file a w z'):=by
  simp only [shape,file,TruthPartialPins.formula,TruthPartialPins.pins,List.map_append,List.map_map,Function.comp_def,
    List.map_cons,List.map_nil]
theorem width_three (a w:ℕ) (z:Public a w→Bool):
    (file a w z).length≤4*(UniversalOutput.verifier (a+w)).length+1+Fintype.card (Public a w) ∧
      ∀C∈file a w z,C.length≤3:=TruthPartialPins.formula_size _ _

#print axioms exact_count
#print axioms same_shape
end Paper7.PermissionFixedInterpreter
