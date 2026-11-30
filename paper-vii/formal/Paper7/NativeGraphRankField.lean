import Paper7.NativeGraphLayoutBank

/-! Recover each edge's actual source-class ordinal and its two vertex
words by reading the same completed table. All queries reject output
integers above the physical row or label range. -/
namespace Paper7.NativeGraphTable
open NativePhysicalSlots.Packing NativeGraphLabels NativeGraphProgram NativeGraphTrial NativeGraphCounter NativePhysicalSlots
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation PermissionBarePhysicalField

def rankField (P:Ports k) (e:Term k):Field k:=
  ⟨(P.dims 0).plus (.constant 1),.and (.pure_ (less index ((P.dims 0).up.plus (.constant 1))))
   (.ex P.classes_.up (.and (namedClass (up (up P.dims)) e.up.up index)
      (.read (ordCell P.table.up.up (P.dims 0).up.up index e.up.up index.up))))⟩

theorem rank_read (P:Ports k) (e:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B)
    (ready:Ready P v m C a x y) (i:Fin E) (idx:e.eval v=i.val):
    Exact (rankField P e) v m C (Packing.rank (graphTag x y a) i).val:=by
  let tag:=graphTag x y a;let c:=number a (tag i);let r:=(Packing.rank tag i).val
  have rle:r≤E:=(Packing.rank tag i).isLt.le.trans (NativePhysicalSlots.count _)
  have hit (j h:ℕ) (jr:j≤E) (cl:h<classes a):
      let z:=extend (extend v j) h
      (namedClass (up (up P.dims)) e.up.up index).holds z m C ∧
       (Rel.read (ordCell P.table.up.up (P.dims 0).up.up index e.up.up index.up)).holds z m C↔h=c.val ∧ j=r:=by
    let z:=extend (extend v j) h
    have legal:=class_ (up (up P.dims)) e.up.up index z m C x y (a:=a)
    simp only [up,z,Term.lifted,index_value] at legal
    dsimp only
    rw [legal ready.sizes_ ready.edge ready.labels_ i idx]
    apply and_congr_right;intro hc
    change (_<C ∧ m _=true)↔_
    rw [ordinal_value];simp only [Term.lifted,index_value,ready.sizes_.1,idx]
    have addr:=accessible (P.table.eval v) E (classes a) h i.val j cl i.isLt.le jr
    rw [and_iff_right (addr.trans_le ready.room),ready.ranks_ h cl i.val i.isLt.le j jr,decide_eq_true_eq]
    subst h;change j=PermissionExposedCompactRank.rank (marks tag c.val) i.val↔j=r
    rw [original_rank tag i]
  refine ⟨?_,?_⟩
  · change r<(P.dims 0).eval v+1;rw [ready.sizes_.1];omega
  · intro j
    simp only [rankField,Rel.holds,less_,Term.plus,Term.eval,Bin.eval,Term.lifted,index_value]
    change (j<(P.dims 0).eval v+1 ∧ ∃h<P.classes_.eval v,_)↔j=r
    rw [ready.sizes_.1,ready.count]
    constructor
    · rintro ⟨jr,h,cl,yes⟩;exact ((hit j h (by omega) cl).mp yes).2
    · rintro rfl;exact ⟨Nat.lt_succ_of_le rle,c.val,c.isLt,(hit r c.val rle c.isLt).mpr ⟨rfl,rfl⟩⟩

def sideField (r:Bool) (P:Ports k) (e:Term k):Field k:=
  ⟨P.dims 3,.and (.pure_ (less index (P.dims 3).up)) (ownerWord r (up P.dims) e.up index)⟩

theorem side_read (r:Bool) (P:Ports k) (e:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B)
    (ready:Ready P v m C a x y) (i:Fin E) (idx:e.eval v=i.val):
    let tag:=graphTag x y a i
    Exact (sideField r P e) v m C (finFunctionFinEquiv (if r then tag.2 else tag.1)).val:=by
  let tag:=graphTag x y a i
  let w:=(finFunctionFinEquiv (if r then tag.2 else tag.1)).val
  have value_:w=history x y a (keyNat r V ((if r then ids y else ids x) i.val)):=by
    cases r <;> simp only [w,tag,graphTag,Bool.false_eq_true,if_false,if_true,keyNat,original_id,finalWord,numeric_code _ (Fin.isLt _),key_left,key_right] <;> rfl
  have small:w<W a:=(finFunctionFinEquiv (if r then tag.2 else tag.1)).isLt
  refine ⟨small.trans_eq ready.sizes_.2.2.2.symm,?_⟩;intro j
  have one:=owns r (up P.dims) e.up index (extend v j) m C x y (a:=a)
  simp only [up,Term.lifted,index_value] at one
  simp only [sideField,Rel.holds,less_,Term.lifted,index_value]
  change (j<(P.dims 3).eval v ∧ _)↔j=w
  rw [ready.sizes_.2.2.2]
  by_cases sj:j<W a
  · rw [and_iff_right sj,one ready.sizes_ ready.edge ready.labels_ i idx sj,←value_];exact eq_comm
  · exact iff_of_false (fun h=>sj h.1) (fun same=>sj (same ▸ small))

end Paper7.NativeGraphTable
#print axioms Paper7.NativeGraphTable.rank_read
#print axioms Paper7.NativeGraphTable.side_read
