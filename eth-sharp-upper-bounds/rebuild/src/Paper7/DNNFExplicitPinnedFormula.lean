import Paper7.DNNFExplicitCompactSize
import Paper7.DNNFExplicitPrintedFormula
import Paper7.AlgebraPermissionIndexedFile

/-! The actual ordinary input has one private sign for each row-major
square vertex. Its public indexed formula keeps every unit and every
retained edge occurrence, and uses the project's original CNF codec. -/
namespace Paper7.DNNF.Explicit.PinnedFile
open DefinitionalCNF

def coords (N:ℕ) [NeZero N] (v:Square N):Fin N×Fin N:=
  (⟨v.1.val,v.1.val_lt⟩,⟨v.2.val,v.2.val_lt⟩)
def name (N:ℕ) [NeZero N] (v:Square N):Fin (N*N):=finProdFinEquiv (coords N v)
theorem name_at (N:ℕ) [NeZero N] (x y:ℕ) (hx:x<N) (hy:y<N):
    (name N (Printed.vertex N (x,y))).val=x*N+y:=by
  change (y:ZMod N).val+N*(x:ZMod N).val=_
  rw [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy];ac_rfl
theorem onto (N:ℕ) [NeZero N]:Function.Surjective (name N):=by
  intro i;obtain ⟨⟨p,q⟩,rfl⟩:=finProdFinEquiv.surjective i
  refine ⟨Printed.vertex N (p.val,q.val),Fin.ext ?_⟩
  rw [name_at N p.val q.val p.isLt q.isLt];change p.val*N+q.val=q.val+N*p.val;ac_rfl

def pins (N:ℕ) [NeZero N] (z:Fin (N*N)→Bool):CNF (Fin (N*N)):=
  (vertices N).map (fun v=>[(name N v,z (name N v))])
def pair (N:ℕ) [NeZero N] (e:Printed.Edge):Clause (Fin (N*N)):=
  [(name N (Printed.vertex N e.1),true),(name N (Printed.vertex N e.2),true)]
def ordinary (N:ℕ) [NeZero N] (z:Fin (N*N)→Bool):=pins N z++(Printed.entries N).map (pair N)
theorem original (N:ℕ) [NeZero N] (z:Fin (N*N)→Bool):
    ordinary N z=rename (name N) (Printed.formula N (z ∘ name N)):=by
  simp only [ordinary,pins,rename,Printed.formula,List.map_append,List.map_map,Function.comp_def,
    Printed.edge,List.map_cons,List.map_nil];rfl
theorem agrees {I:Type} (F:CNF I) (x:I→Bool):Holds F x ↔ Std.Sat.CNF.Sat x F:=by
  have h (c:Clause I):clauseValue x c=Std.Sat.CNF.Clause.eval x c:=by
    change c.any _=c.any _
    congr 1;funext lit;obtain ⟨i,b⟩:=lit;cases b <;>cases h:x i <;>simp [literalValue,h]
  simp only [Holds,Std.Sat.CNF.sat_def,Std.Sat.CNF.eval,List.all_eq_true,h]
theorem satisfies (N:ℕ) [NeZero N] (z y:Fin (N*N)→Bool):
    Holds (ordinary N z) y↔y=z ∧ (graph N).pos (z ∘ name N):=by
  rw [original,holds_rename,agrees,Printed.formula_sat]
  apply and_congr_left;intro _
  refine ⟨fun h=>?_,fun h=>h ▸ rfl⟩
  funext i;obtain ⟨v,rfl⟩:=onto N i;exact congrFun h v

open scoped Classical in
theorem count (N:ℕ) [NeZero N] (z:Fin (N*N)→Bool):
    PinnedCNF.modelCount (ordinary N z)=if (graph N).pos (z ∘ name N) then 1 else 0:=by
  classical
  unfold PinnedCNF.modelCount
  split_ifs with h
  · calc
      _=({z}:Finset (Fin (N*N)→Bool)).card:=by
        congr 1;ext y
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        simp only [←Std.Sat.CNF.sat_def,←agrees,satisfies,h,and_true]
      _=1:=by simp
  · calc
      _=(∅:Finset (Fin (N*N)→Bool)).card:=by
        congr 1;ext y
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty]
        simp only [←Std.Sat.CNF.sat_def,←agrees,satisfies,h,and_false]
      _=0:=by simp

def file (N:ℕ) [NeZero N] (z:Fin (N*N)→Bool):=PermissionIndexedFile.write (ordinary N z)
theorem parses (N:ℕ) [NeZero N] (z:Fin (N*N)→Bool)(t:List Bool):
    PermissionIndexedFile.parse (file N z++t)=some (⟨N*N,ordinary N z⟩,t):=PermissionIndexedFile.read _ _
theorem clauses (N:ℕ) [NeZero N] (z:Fin (N*N)→Bool):
    (ordinary N z).length=N*N+(Printed.entries N).length:=by simp [ordinary,pins,vertices_length]
theorem lengths (N:ℕ) [NeZero N] (z:Fin (N*N)→Bool):
    OrdinaryPermissions.lengthSum (ordinary N z)=N*N+2*(Printed.entries N).length:=by
  simp [OrdinaryPermissions.lengthSum,ordinary,pins,pair,vertices_length,List.map_const',Function.comp_def,Nat.mul_comm]
theorem bits_bound (N:ℕ) [NeZero N] (z:Fin (N*N)→Bool):let B:=BitStream.addressWidth (6*(N*N)+1)
    (file N z).length≤3*B+1+5*(N*N)+9*(N*N)*(B+2):=by
  have k:=Printed.entries_length N
  have c: (ordinary N z).length≤5*(N*N):=by rw [clauses];omega
  have l:OrdinaryPermissions.lengthSum (ordinary N z)≤9*(N*N):=by rw [lengths];omega
  have w:PermissionIndexedFile.width (N*N) (ordinary N z).length≤BitStream.addressWidth (6*(N*N)+1):=
    BitStream.width_mono (by omega)
  have mult:=Nat.mul_le_mul l (Nat.add_le_add_right w 2)
  rw [file,PermissionIndexedFile.length];omega

end Paper7.DNNF.Explicit.PinnedFile
#print axioms Paper7.DNNF.Explicit.PinnedFile.count
#print axioms Paper7.DNNF.Explicit.PinnedFile.bits_bound
