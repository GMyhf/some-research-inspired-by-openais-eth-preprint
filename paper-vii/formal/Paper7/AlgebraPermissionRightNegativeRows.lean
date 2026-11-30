import Paper7.AlgebraPermissionExposedPositiveSerializer
import Paper7.AlgebraPermissionUniversalLiteralPadding
import Paper7.AlgebraPermissionExposedOrderedBytes

/-! The right-endpoint padding is printed as ordinary negative
singleton clauses on consecutive genuine variable names. -/
namespace Paper7.PermissionRightNegativeRows
open DefinitionalCNF PermissionIndexedFile PermissionExposedInputFile PermissionExposedWriting
  PermissionExposedRecordWriter PermissionExposedWriteLoop CircuitEncoding.Code
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages.Preparation

def tail_ (s u:ℕ):CNF (Fin (s+u)):=List.ofFn (fun j:Fin u=>[(Fin.natAdd s j,false)])
def padded (F:CNF (Fin s)) (u:ℕ):CNF (Fin (s+u)):=rename (Fin.castAdd u) F++tail_ s u
theorem size (F:CNF (Fin s)) (u:ℕ):(padded F u).length=F.length+u ∧
    OrdinaryPermissions.lengthSum (padded F u)=OrdinaryPermissions.lengthSum F+u:=by
  constructor
  · simp [padded,rename,tail_]
  · simp only [OrdinaryPermissions.lengthSum,padded,rename,List.map_append,List.sum_append,List.map_map,
      Function.comp_def,List.length_map,tail_,List.map_ofFn,List.sum_ofFn,List.length_cons,List.length_nil]
    simp
theorem pieces (F:CNF (Fin s)) (u w:ℕ):clauses w (padded F u)=clauses w F++clauses w (tail_ s u):=by
  simp only [padded,rows_eq,List.flatMap_append,rename,List.flatMap_map,PermissionExposedOrderedBytes.cast_row]
theorem semantic (F:CNF (Fin s)) (u:ℕ):
    Fintype.card {z:Fin (s+u)→Bool // Holds (padded F u) z}=Fintype.card {z:Fin s→Bool // Holds F z}:=by
  classical
  let A:=PermissionUniversalLiteralPadding.finalFormula F (Fin u)
  let e:Fin s⊕Fin u≃Fin (s+u):=finSumFinEquiv
  have yes (z:Fin (s+u)→Bool):Holds (padded F u) z ↔ Holds A (z∘e):=by
    rw [padded,holds_append,holds_rename,PermissionUniversalLiteralPadding.holds]
    have left_:(z∘Fin.castAdd u)=((z∘e)∘Sum.inl):=rfl
    rw [left_];apply and_congr_right;intro _
    constructor
    · intro g j;have b:=g _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
      simpa [e,clauseValue,literalValue] using b
    · intro g C mem;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp mem
      have b:=g j;simpa [e,clauseValue,literalValue] using b
  let map: {z:Fin (s+u)→Bool // Holds (padded F u) z}≃{z:Fin s⊕Fin u→Bool // Holds A z}:=
    Equiv.subtypeEquiv (e.symm.arrowCongr (Equiv.refl Bool)) yes
  exact (Fintype.card_congr map).trans (Fintype.card_congr (PermissionUniversalLiteralPadding.models F (Fin u)))

def block (w x:ℕ):List Bool:=[true,false,false]++field w x
theorem len (w x:ℕ):(block w x).length=w+3:=by simp [block,field_length]
theorem bytes (w s u:ℕ):clauses w (tail_ s u)=tape (fun j=>block w (s+j)) u:=by
  rw [rows_eq]
  have inds:(List.range u)=List.ofFn (fun j:Fin u=>j.val):=by
    apply List.ext_getElem (by simp);intro j hj hk;simp
  simp only [tape,inds,tail_,List.flatMap_def,List.map_ofFn,Function.comp_def]
  apply congrArg List.flatten;apply congrArg List.ofFn;funext j
  simp [row,PermissionFileAddress.row,literals,block,Fin.natAdd]
theorem distance (w s u:ℕ):(tape (fun j=>block w (s+j)) u).length=u*(w+3):=by
  induction u with
  | zero=>simp [tape]
  | succ u ih=>rw [extend_,List.length_append,ih,len,Nat.succ_mul]

def one (w x a top:Term d):Family d:=
  .seq (unary (.constant 1) a) (literal w x a (a.plus (.constant 2)) top (fun _=>false))
theorem one_row (w x a top:Term d) (v:Fin d→ℕ) (m:ℤ→Bool)
    (room:a.eval v+w.eval v+3≤top.eval v) (fits:x.eval v<2^w.eval v):
    Writes (top.eval v) (a.eval v) (block (w.eval v) (x.eval v)) m (rows 0 m ((one w x a top).rows v)):=by
  let mid:=rows 0 m ((PermissionExposedRecordWriter.unary (.constant 1) a).rows v)
  have left:=unary_bytes (.constant 1) a v m (top.eval v) (by change a.eval v+1≤_;omega)
  have right:=literal_bytes w x a (a.plus (.constant 2)) top (fun _=>false) v mid (by change a.eval v+2+1+w.eval v≤_;omega) fits
  change Writes _ _ ([true,false]++(false::field (w.eval v) (x.eval v))) m _
  apply PermissionExposedWriting.append (top.eval v) (a.eval v) [true,false] (false::field (w.eval v) (x.eval v)) m mid _ (by change a.eval v+2≤_;omega) left
  exact right

def body (w s a top:Term d):Family (d+1):=let j:=ResidueSlices.index d
  one w.up (s.up.plus j) (PermissionExposedPositiveSerializer.position a.up w.up j) top.up
def family (w s u a top:Term d):Family d:=.each u (body w s a top)
theorem printed (w s u a top:Term d) (v:Fin d→ℕ) (m:ℤ→Bool)
    (room:a.eval v+u.eval v*(w.eval v+3)≤top.eval v) (fits:s.eval v+u.eval v≤2^w.eval v):
    Writes (top.eval v) (a.eval v) (clauses (w.eval v) (tail_ (s.eval v) (u.eval v))) m
      (rows 0 m ((family w s u a top).rows v)):=by
  rw [bytes];apply PermissionExposedWriteLoop.printed u (body w s a top) v m 0 (a.eval v) (top.eval v) _ (Nat.zero_le _) (by rwa [distance])
  intro j hj old _
  let e:=extend v j;let k:=ResidueSlices.index d
  have lv (x:Term d):x.up.eval e=x.eval v:=Term.lifted ..
  have jv:k.eval e=j:=by simp only [e,k,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  have dst:(PermissionExposedPositiveSerializer.position a.up w.up k).eval e=a.eval v+j*(w.eval v+3):=by
    simp only [PermissionExposedPositiveSerializer.position,Term.plus,Term.times_value,Term.eval,Bin.eval,lv,jv]
  have name_:(s.up.plus k).eval e=s.eval v+j:=by change s.up.eval e+k.eval e=_;rw [lv,jv]
  have full:(j+1)*(w.eval v+3)≤u.eval v*(w.eval v+3):=Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at full
  have good:=one_row w.up (s.up.plus k) (PermissionExposedPositiveSerializer.position a.up w.up k) top.up e old
    (by rw [dst,lv,lv];omega) (by rw [name_,lv];omega)
  simpa only [distance,lv,name_,dst] using good

#print axioms printed
#print axioms semantic
end Paper7.PermissionRightNegativeRows
