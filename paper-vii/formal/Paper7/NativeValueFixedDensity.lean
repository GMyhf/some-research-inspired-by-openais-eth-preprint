import Paper7.AlgebraPermissionIndexedFile
import Paper7.CircuitLanguageExactWidthCNFTransfer
import Paper7.NativeSignedRadix

/-! Exact padding in the original all-values equivalence. Every new
variable is forced by its own positive unit and every old declared
variable, including an unused one, remains a distinct free coordinate. -/
noncomputable section
namespace Paper7.NativeValueOracle.FixedDensity
open DefinitionalCNF CircuitLanguages CircuitLanguages.Preparation CountCompiler ReductionLanguages
open scoped BigOperators

def units (n m:ℕ):CNF (Fin (n+m)):=List.ofFn (fun j:Fin m=>[(Fin.natAdd n j,true)])
def added {n:ℕ} (F:CNF (Fin n)):CNF (Fin (n+F.length)):=rename (Fin.castAdd F.length) F++units n F.length

theorem membership {n m:ℕ} (z:Fin (n+m)→Bool):
    Holds (units n m) z ↔ ∀j:Fin m,z (Fin.natAdd n j)=true:=by
  constructor
  · intro h j;simpa [clauseValue,literalValue] using h _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  · intro h c hc;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hc;simpa [clauseValue,literalValue] using h j

theorem meaning {n:ℕ} (F:CNF (Fin n)) (z:Fin (n+F.length)→Bool):
    Holds (added F) z ↔ Holds F (z∘Fin.castAdd F.length) ∧ ∀j:Fin F.length,z (Fin.natAdd n j)=true:=by
  rw [added,holds_append,holds_rename,membership]

def models {n:ℕ} (F:CNF (Fin n)):
    {z:Fin (n+F.length)→Bool//Holds (added F) z}≃{z:Fin n→Bool//Holds F z}:=
  {toFun:=fun z=>⟨z.val∘Fin.castAdd F.length,((meaning F z.val).mp z.property).1⟩
   invFun:=fun x=>⟨Fin.append x.val (fun _:Fin F.length=>true),(meaning F _).mpr (by
     exact ⟨by simpa only [Function.comp_def,Fin.append_left] using x.property,fun j=>Fin.append_right ..⟩)⟩
   left_inv:=fun z=>by
     apply Subtype.ext;funext i
     refine Fin.addCases (m:=n) (n:=F.length) (fun j=>?_) (fun j=>?_) i
     · exact Fin.append_left (z.val∘Fin.castAdd F.length) (fun _:Fin F.length=>true) j
     · exact (Fin.append_right (z.val∘Fin.castAdd F.length) (fun _:Fin F.length=>true) j).trans (((meaning F z.val).mp z.property).2 j).symm
   right_inv:=fun x=>by apply Subtype.ext;funext i;exact Fin.append_left x.val (fun _:Fin F.length=>true) i}

def num {V:Type} (F:CNF V):ℕ:=Nat.card {z:V→Bool//Holds F z}
theorem count {n:ℕ} (F:CNF (Fin n)):num (added F)=num F:=Nat.card_congr (models F)
theorem density {n:ℕ} (F:CNF (Fin n)):
    (added F).length=2*F.length ∧ (added F).length≤2*(n+F.length):=by
  have eq:(added F).length=F.length+F.length:=by simp [added,rename,units]
  omega
theorem wide {n:ℕ} (F:CNF (Fin n)) (w:∀c∈F,c.length≤3):∀c∈added F,c.length≤3:=by
  intro c hc;rcases List.mem_append.mp hc with old|new_
  · obtain ⟨d,hd,rfl⟩:=List.mem_map.mp old;simpa only [List.length_map] using w d hd
  · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp new_;change 1≤3;decide
theorem range_ {n:ℕ} (F:CNF (Fin n)):num F≤2^n:=by
  classical
  have h:=Nat.card_le_card_of_injective (Subtype.val (p:=fun z:Fin n→Bool=>Holds F z)) Subtype.val_injective
  simpa [num,Nat.card_fun] using h
theorem root_precision {n:ℕ} (F:CNF (Fin n)):
    ((num (added F):FinitePrecision.Word (n+F.length+1))).val=num F:=by
  rw [count,ZMod.val_natCast]
  apply Nat.mod_eq_of_lt
  exact (range_ F).trans_lt (Nat.pow_lt_pow_right (by decide:1<2) (by omega))
theorem original {n:ℕ} (F:CNF (Fin n)) (short:∀c∈F,c.length≤3):
    PermissionIndexedFile.parse (PermissionIndexedFile.write (added F))=some (⟨n+F.length,added F⟩,[]) ∧
    (added F).length=2*F.length ∧ (added F).length≤2*(n+F.length) ∧ (∀c∈added F,c.length≤3) ∧
    ((num (added F):FinitePrecision.Word (n+F.length+1))).val=num F:=
  ⟨by simpa only [List.append_nil] using PermissionIndexedFile.read (added F) [],(density F).1,(density F).2,wide F short,root_precision F⟩

end Paper7.NativeValueOracle.FixedDensity
#print axioms Paper7.NativeValueOracle.FixedDensity.original
