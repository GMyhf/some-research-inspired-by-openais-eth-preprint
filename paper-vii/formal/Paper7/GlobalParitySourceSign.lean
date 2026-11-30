import Paper7.PermissionGeneralPhaseLiteral
import Paper7.PermissionBareRecordAtoms
import Paper7.GlobalParityHamiltonianSource

/-! Determine a chronological literal's sign from the original cursor and its
actual signed record, including variable-length and empty preceding clauses. -/
namespace Paper7.GlobalParitySourceSign
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedSourceLocation PermissionBareRecordRelation
open PermissionExposedVariableSlots PermissionExposedVariableTest PermissionExposedRowLocation PermissionExposedInputFile
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter NativeBinary
def leq (i j:Term k):Rel k:=.pure_ (.eq (i.minus j) (.constant 0))
theorem leq_ (i j:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (N:ℕ):(leq i j).holds v m N↔i.eval v≤j.eval v:=Nat.sub_eq_zero_iff_le
def leaf (a:Layout d) (c e:Term d) (p:Slot):Rel d:=
  let j:=p.2.val;let k:=p.1.val;let s:=first a.ptr c (e.minus (.constant j))
  .and (leq (.constant j) e) (.and (leq s a.bytes_)
    (.and (embed (guardF a.ptr a.bytes_ c s k))
      (.read (PermissionExposedOriginalRow.address s (.constant k) (.constant j) a.ptr))))
def At (F:CNF (Fin n)) (c:Fin F.length) (e:ℕ) (p:Slot):Prop:=
  ∃h:p.2.val<F[c].length,p.1.val=F[c].length ∧ (numbering F ⟨c,⟨p.2.val,h⟩⟩).val=e ∧ F[c][p.2.val].2=true
theorem at_ (F:CNF (Fin n)) (a:Layout d) (c e:Term d) (r:Fin F.length) (p:Slot) (v:Fin d→ℕ)
    (m:ℤ→Bool) (pre:Ready F a v m) (cc:c.eval v=r.val):
    (leaf a c e p).holds v m (a.end_.eval v) ↔ At F r (e.eval v) p:=by
  let j:=p.2.val;let k:=p.1.val;let b:=e.minus (.constant j);let s:=first a.ptr c b
  let P:=PermissionExposedOriginalRow.address s (.constant k) (.constant j) a.ptr
  have bv:b.eval v=e.eval v-j:=rfl
  have sv:s.eval v=3*PermissionIndexedFile.width n F.length+1+r.val+(e.eval v-j)*(PermissionIndexedFile.width n F.length+2):=by rw [first_eval,pre.ptr,cc,bv]
  have pv (src:s.eval v=start F r.val) (arity:k=F[r].length):P.eval v=pos F r j:=by
    rw [PermissionExposedOriginalRow.address_,src,pre.ptr];change start F r.val+k+1+j*(_+1)=_;rw [arity];rfl
  have cap:(PermissionIndexedFile.write F).length≤a.end_.eval v:=by have z:=pre.cursors;rw [pre.len] at z;omega
  have test (win:s.eval v≤a.bytes_.eval v):(embed (guardF a.ptr a.bytes_ c s k)).holds v m (a.end_.eval v) ↔
      s.eval v=start F r.val ∧ k=F[r].length:=atom (guarded F m pre.known a.ptr a.bytes_ c s v k (a.end_.eval v) r pre.ptr pre.len cc win pre.cursors) le_rfl
  have read_ (ok:j<F[r].length) (src:s.eval v=start F r.val) (arity:k=F[r].length):
      (Rel.read P).holds v m (a.end_.eval v) ↔ F[r][j].2=true:=by
    let u:Fin F[r].length:=⟨j,ok⟩
    have safe:=pointer_fit F r u;have room_:pos F r j<(PermissionIndexedFile.write F).length:=by change pos F r j+1+_≤_ at safe;omega
    have eq:m (pos F r j)=F[r][j].2:=(pre.known.1 _ room_).symm.trans (sign_bit F r u)
    change P.eval v<a.end_.eval v ∧ m (P.eval v)=true ↔ _;rw [pv src arity,eq];exact and_iff_right (room_.trans_le cap)
  change (leq (.constant j) e).holds v m _ ∧ (leq s a.bytes_).holds v m _ ∧ (embed (guardF a.ptr a.bytes_ c s k)).holds v m _ ∧ (Rel.read P).holds v m _ ↔ _
  rw [leq_,leq_];change (j≤_ ∧ _ ∧ _ ∧ _)↔_
  constructor
  · rintro ⟨small,win,found,bit⟩
    obtain ⟨src,arity⟩:=(test win).mp found
    have ok:j<F[r].length:=p.2.isLt.trans_eq arity
    have eq:e.eval v-j=total (F.take r.val):=(PermissionExposedSourceOrdinal.identified F r _).mp (src.symm.trans sv)
    refine ⟨ok,arity,?_,(read_ ok src arity).mp bit⟩
    rw [PermissionExposedSourceOrdinal.position];change total (F.take r.val)+j=e.eval v;omega
  · rintro ⟨ok,arity,ord_,hit⟩
    rw [PermissionExposedSourceOrdinal.position] at ord_
    change total (F.take r.val)+j=e.eval v at ord_
    have rank_:e.eval v-j=total (F.take r.val):=by omega
    have src:s.eval v=start F r.val:=by rw [sv,rank_,PermissionExposedSourceOrdinal.offset F r.val r.isLt.le]
    have win:s.eval v≤a.bytes_.eval v:=by rw [src,pre.len];have z:=PermissionExposedInputFile.room F r;omega
    exact ⟨by omega,win,(test win).mpr ⟨src,arity⟩,(read_ ok src arity).mpr hit⟩

def union_ (g:α→Rel d):List α→Rel d
  | []=>fixed_ false | x::xs=>.or (g x) (union_ g xs)
theorem in_union (g:α→Rel d) (xs:List α) (v:Fin d→ℕ) (m:ℤ→Bool) (N:ℕ):
    (union_ g xs).holds v m N↔∃x∈xs,(g x).holds v m N:=by
  induction xs with
  | nil=>simp [union_,fixed_ok]
  | cons x xs ih=>change (_ ∨ (union_ g xs).holds v m N) ↔ _;rw [ih];simp only [List.mem_cons,exists_eq_or_imp]
def sign (a:Layout d) (e:Term d):Rel d:=.ex a.rows_ (union_ (leaf a.up index e.up) slots)
def Positive (F:CNF (Fin n)) (e:ℕ):Prop:=∃p:Position F,(numbering F p).val=e ∧ F[p.1][p.2].2=true
theorem original (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d) (e:Term d) (v:Fin d→ℕ)
    (m:ℤ→Bool) (pre:Ready F a v m):(sign a e).holds v m (a.end_.eval v) ↔ Positive F (e.eval v):=by
  change (∃r<a.rows_.eval v,(union_ _ slots).holds _ m _)↔_
  rw [pre.rows_];simp only [in_union]
  have hit (r:Fin F.length) (p:Slot):
      (leaf a.up index e.up p).holds (extend v r.val) m (a.end_.eval v)↔At F r (e.eval v) p:=by
    have h:=at_ F a.up index e.up r p _ m (lift pre r.val) (index_value ..)
    simpa only [Layout.up,Term.lifted] using h
  constructor
  · rintro ⟨r,hr,p,_,yes⟩;let c:Fin F.length:=⟨r,hr⟩
    obtain ⟨ok,_,h1,h2⟩:=(hit c p).mp yes;exact ⟨⟨c,⟨p.2.val,ok⟩⟩,h1,h2⟩
  · rintro ⟨⟨c,j⟩,ord_,bit⟩
    let k:Fin 4:=⟨F[c].length,Nat.lt_succ_of_le (three _ (List.getElem_mem c.isLt))⟩
    let p:Slot:=⟨k,j⟩
    exact ⟨c.val,c.isLt,p,covers p,(hit c p).mpr ⟨j.isLt,rfl,ord_,bit⟩⟩
theorem signed (F:CNF (Fin n)) (i:Fin (total F)):Positive F i ↔ (GlobalParityHamiltonianSource.table F).sign i=true:=by
  constructor
  · rintro ⟨p,eq,yes⟩;have z:p=(numbering F).symm i:=(numbering F).eq_symm_apply.mpr (Fin.ext eq);subst p;exact yes
  · intro y;exact ⟨(numbering F).symm i,congrArg Fin.val ((numbering F).apply_symm_apply i),y⟩
#print axioms original
end Paper7.GlobalParitySourceSign
