import Paper7.MainUniformJetProgram

/-! Relate finite tape indices to source subtrees and to the order used by
the physical batch writer. No offset or size table accompanies the tokens. -/
namespace Paper7.MainUniform.JetCompilation
open Postfix Dag

def Positioned (B W m s:ℕ) (ts:List (Token J)):Prop:=∀j:Fin ts.length,TokenOK B W m (s+j.val) ts[j.val]

theorem positioned_append (B W m s:ℕ) (l r:List (Token J)) (hl:Positioned B W m s l)
    (hr:Positioned B W m (s+l.length) r):Positioned B W m s (l++r):=by
  intro j
  by_cases left:j.val < l.length
  · rw [List.getElem_append_left left];exact hl ⟨j.val,left⟩
  · have end_:j.val < l.length+r.length:=by simpa only [List.length_append] using j.isLt
    have rest:j.val-l.length < r.length:=by omega
    rw [List.getElem_append_right (Nat.le_of_not_gt left)]
    have e:s+j.val=(s+l.length)+(j.val-l.length):=by omega
    rw [e];exact hr ⟨j.val-l.length,rest⟩

theorem positions (B W m s:ℕ) (a:Term J) (ok:valid B W m a):Positioned B W m s a.tokens:=by
  induction a generalizing s with
  | atom v=>intro j;have e:j.val=0:=by have h:=j.isLt;change j.val < 1 at h;omega
            simp only [Term.tokens,e,List.getElem_cons_zero,Nat.add_zero];exact ok
  | binary b l r hl hr=>
    simp only [Term.tokens,List.append_assoc]
    apply positioned_append _ _ _ _ _ _ (hl _ ok.1)
    apply positioned_append _ _ _ _ _ _ (hr _ ok.2)
    intro j;have e:j.val=0:=by have h:=j.isLt;change j.val < 1 at h;omega
    simp only [e,List.getElem_cons_zero,Nat.add_zero]
    have n:=l.positive;have rr:=r.positive
    change 0 < r.count ∧ r.count < s+l.count+r.count
    exact ⟨rr,by omega⟩

theorem stream_table (W s:ℕ) (ts:List (Token J)):stream W s ts=
    (List.ofFn (fun j:Fin ts.length=>rows W (s+j.val) ts[j.val])).flatten:=by
  induction ts generalizing s with
  | nil=>rfl
  | cons t ts ih=>
    rw [stream,ih,List.ofFn_succ,List.flatten_cons]
    simp only [Fin.val_zero,Nat.add_zero,List.getElem_cons_zero,Fin.val_succ,List.getElem_cons_succ,Nat.succ_add,Nat.add_succ]

theorem token_table (B W i:ℕ) (t:Token J):(rows W i t).flatMap (Row.bytes B)=
    (List.ofFn (fun j:Fin J=>(col W i t j).flatMap (Row.bytes B))).flatten:=by
  simp only [rows,Rectangle.list,←List.map_coe_finRange,List.flatMap_map,List.flatMap_assoc,List.ofFn_eq_map]
  rw [←List.flatMap_def];apply List.flatMap_congr;intro j _
  simp only [activeCol,dif_pos j.isLt]

theorem body_table (B W s:ℕ) (ts:List (Token J)):(stream W s ts).flatMap (Row.bytes B)=
    (List.ofFn (fun j:Fin ts.length=>(rows W (s+j.val) ts[j.val]).flatMap (Row.bytes B))).flatten:=by
  rw [stream_table,List.ofFn_eq_map,List.ofFn_eq_map,←List.flatMap_def,←List.flatMap_def,List.flatMap_assoc]
end Paper7.MainUniform.JetCompilation
#print axioms Paper7.MainUniform.JetCompilation.positions
#print axioms Paper7.MainUniform.JetCompilation.body_table
