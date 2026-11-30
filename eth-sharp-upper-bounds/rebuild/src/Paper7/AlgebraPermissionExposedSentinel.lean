import Paper7.AlgebraPermissionExposedUnadvisedQuery
import Paper7.AlgebraPermissionExposedSheetBudget

/-! A bounded output window is first filled with a constant, then
overwritten by the true file. The untouched suffix identifies its end
without requiring the file length as an input to the machine. -/
namespace Paper7.PermissionExposedSentinel
open PermissionExposedWriting NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree

def pad (xs:List Bool) (n:ℕ) (b:Bool):List Bool:=List.ofFn fun i:Fin n=>xs[i.val]?.getD b
theorem pad_length (xs:List Bool) (n:ℕ) (b:Bool):(pad xs n b).length=n:=List.length_ofFn

theorem read {cap a:ℕ} {xs:List Bool} {m out:ℤ→Bool} (h:Writes cap a xs m out) (j:Fin xs.length):
    out (a+j.val:ℕ)=xs[j]:=by
  have eq:view out a xs.length=List.ofFn (fun i:Fin xs.length=>xs[i]):=h.1.trans (List.ofFn_get xs).symm
  exact view_field _ _ _ _ eq j

def program (A:Term d→Family d) (n a:Term d) (b:Bool):Family d:=.seq (repeat_ n a b) (A a)
theorem written (A:Term d→Family d) (n a:Term d) (b:Bool) (v:Fin d→ℕ) (m:ℤ→Bool) (xs:List Bool) (N cap:ℕ)
    (below:N≤a.eval v) (room:a.eval v+n.eval v≤cap) (fits:xs.length≤n.eval v)
    (file:∀q,agree N q m→Writes cap (a.eval v) xs q (rows 0 q ((A a).rows v))):
    Writes cap (a.eval v) (pad xs (n.eval v) b) m (rows 0 m ((program A n a b).rows v)):=by
  let s:=rows 0 m ((repeat_ n a b).rows v);let out:=rows 0 s ((A a).rows v)
  have at_:=repeated n a b v m cap
  have keep:agree N s m:=fun j hj=>at_.2 j (by omega) (Or.inl (hj.trans_le below))
  have pasted:=file s keep
  change Writes _ _ _ m (rows 0 m ((repeat_ n a b).rows v++(A a).rows v))
  rw [rows_append]
  constructor
  · rw [pad_length,view_ofFn]
    apply congrArg List.ofFn;funext j
    by_cases in_:j.val<xs.length
    · have yes:=read pasted ⟨j.val,in_⟩
      rw [List.getElem?_eq_getElem in_];exact yes
    · have unchanged:=pasted.2 (a.eval v+j.val) (by have:=j.isLt;omega) (Or.inr (by omega))
      let J:Fin (List.replicate (n.eval v) b).length:=⟨j.val,by rw [List.length_replicate];exact j.isLt⟩
      have init:=read at_ J
      rw [Fin.getElem_fin,List.getElem_replicate] at init
      rw [List.getElem?_eq_none (by omega)];exact unchanged.trans init
  · intro j hj outside;rw [pad_length] at outside
    have old:=pasted.2 j hj (by rcases outside with o|o;exact .inl o;right;omega)
    apply old.trans (at_.2 j hj ?_);rwa [List.length_replicate]

#print axioms written
end Paper7.PermissionExposedSentinel
