import Paper7.GlobalParityFlattenPositions
import Paper7.GlobalParityScopedBlocks

/-! An old literal keeps its signed cell; its occurrence copy is named
by the actual chronological prefix plus its in-row location. The same
program serves the first and the economical second source clone. -/
namespace Paper7.GlobalParityClauseStamp
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityClauseBlocks GlobalParityClauseIndex DefinitionalCNF CNFCloning PermissionDiagonalOrder
def bodyRow (i:Term k):Cl k→Cl k
  | []=>[]
  | l::ls=>(i,l.2)::bodyRow (i.plus (.constant 1)) ls
def row (i:ℕ) (l:Clause A):Clause ℕ:=(tag (fun _=>1) i l).map (fun z=>(z.1,z.2.2))
theorem row_ (m:ℕ→Bool) (i:Term k) (l:Cl k) (v:Fin k→ℕ):
    clauseValue m (bodyRow i l) v=row (i.eval v) (clauseValue m l v):=by
  induction l generalizing i with
  | nil=>rfl
  | cons x c ih=>change (i.eval v,signValue m x.2 v)::clauseValue m (bodyRow _ c) v=(i.eval v,signValue m x.2 v)::_;rw [ih];rfl
def content (n:ℕ) (F:CNF A):CNF ℕ:=(tag List.length 0 F).map (fun z=>row (n+z.1) z.2)
def code (n:Term k) (p:Blocks Cl k):Blocks Cl k:=
  GlobalParityScopedBlocks.splice (fun i (x:Term _×Cl _)=>.one (bodyRow ((n.rename i).plus x.1) x.2))
    (locate moveC keys p id (.constant 0)) id
theorem full (m:ℕ→Bool) (n:Term k) (p:Blocks Cl k) (v:Fin k→ℕ):
    (code n p).denote (clauseValue m) v=content (n.eval v) (p.denote (clauseValue m) v):=by
  let L:=locate moveC keys p id (.constant 0)
  have found:L.denote (GlobalParityLocatedBlocks.valued (clauseValue m)) v=tag List.length 0 (p.denote (clauseValue m) v):=
    GlobalParityLocatedBlocks.correct (clauseValue m) moveC keys List.length (movedC m) (keys_ m) p id (.constant 0) v
  change (GlobalParityScopedBlocks.splice _ L id).denote _ v=_
  rw [GlobalParityScopedBlocks.exact_ (GlobalParityLocatedBlocks.valued (clauseValue m)) (clauseValue m) _ (fun env z=>[row (n.eval env+z.1) z.2])]
  · rw [found,content,List.map_eq_flatMap];rfl
  · intro e i x w;change [clauseValue m (bodyRow _ _) w]=_;rw [row_]
    change [row ((n.rename i).eval w+x.1.eval w) _]=_;rw [Term.renamed];rfl
theorem at_ (w:X→ℕ) (l:List X) (b:ℕ) (i:Fin l.length):
    (tag w b l)[i.val]'(i.isLt.trans_eq (GlobalParityFlattenPositions.taglen w b l).symm)=
    (b+charge w (l.take i.val),l[i]):=by
  induction l generalizing b with
  | nil=>exact Fin.elim0 i
  | cons x l ih=>induction i using Fin.cases with
    | zero=>simp [tag,charge]
    | succ i=>change (tag w (b+w x) l)[i.val]'_=(b+charge w (x::l.take i.val),l[i])
              rw [ih];simp [charge,Nat.add_assoc]
theorem indexed (name_:V→ℕ) (n:ℕ) (F:CNF V):
    content n (rename name_ F)=List.ofFn (fun c:Fin F.length=>List.ofFn (fun j:Fin F[c].length=>
      (n+(numbering F ⟨c,j⟩).val,F[c][j].2))):=by
  let S:=rename name_ F
  have rows:S.length=F.length:=List.length_map _
  have widths (i:ℕ):charge List.length (S.take i)=total (F.take i):=by
    simp [S,rename,←List.map_take,charge,total,List.map_map,Function.comp_def]
  change content n S=_
  apply List.ext_getElem
  · simp [content,GlobalParityFlattenPositions.taglen,rows]
  · intro i hi _
    have ic:i<S.length:=by simpa [content,GlobalParityFlattenPositions.taglen] using hi
    let u:Fin S.length:=⟨i,ic⟩;let c:Fin F.length:=⟨i,ic.trans_eq rows⟩
    change ((tag List.length 0 S).map _)[i]=_
    rw [List.getElem_map,at_ List.length S 0 u,List.getElem_ofFn]
    change row (n+(0+charge List.length (S.take i))) S[i]=List.ofFn (fun j:Fin F[c].length=>(n+(numbering F ⟨c,j⟩).val,F[c][j].2))
    rw [widths,Nat.zero_add]
    have sr:S[i]=F[c].map (fun l=>(name_ l.1,l.2)):=List.getElem_map ..
    rw [sr];apply List.ext_getElem
    · simp [row,GlobalParityFlattenPositions.taglen]
    · intro j hj _
      have jf:j<(F[c].map (fun l=>(name_ l.1,l.2))).length:=by simpa [row,GlobalParityFlattenPositions.taglen] using hj
      let t:Fin (F[c].map (fun l=>(name_ l.1,l.2))).length:=⟨j,jf⟩
      change ((tag (fun _=>1) (n+total (F.take i)) (F[c].map (fun l=>(name_ l.1,l.2)))).map (fun z=>(z.1,z.2.2)))[j]=_
      rw [List.getElem_map,at_ (fun _=>1) _ _ t,List.getElem_ofFn,PermissionExposedSourceOrdinal.position]
      simp only [Fin.getElem_fin,charge,List.map_const',List.sum_replicate,smul_eq_mul,Nat.mul_one,List.length_take,List.length_map]
      have orig:j<F[c].length:=by simpa using jf
      change (n+total (F.take i)+min j F[c].length,(F[c].map (fun l=>(name_ l.1,l.2)))[j].2)=(n+(total (F.take i)+j),F[c][j].2)
      rw [Nat.min_eq_left (show j≤F[c].length by simpa using jf.le),List.getElem_map,Nat.add_assoc]
#print axioms indexed
end Paper7.GlobalParityClauseStamp

