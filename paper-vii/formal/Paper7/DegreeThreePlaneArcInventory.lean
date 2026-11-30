import Paper7.DegreeThreePlaneArcRows

/-! A normal form for all enabled arc slots after a whole phase. Each
old row that survives is untouched. Of the four split slots only the
two exterior arcs survive, and every remaining slot is one of the
fourteen arcs of its own ladder. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.ArcBank
open PlaneCross Trace
open scoped Classical
variable {L:Type} {W:Wired L} (P:Presentation W) (a b:W.E) (es:List (W.E×Bool))
abbrev k:=es.length
abbrev tr:=Trace.tracks a es
def host (e:W.E):Arc:=(P.view.v (W.G.src e),P.view.v (W.G.dst e))
theorem host_eq (e:W.E):ends P.code (P.view.e e)=host P e:=Prod.ext (P.view.src e) (P.view.dst e)
def splitName (m:ℕ) (i:ℕ) (exit_:Bool):ℕ:=m+4*i+(if exit_ then 3 else 0)
def splitArc (n:ℕ) (i:ℕ) (x:Arc) (exit_:Bool):Arc:=if exit_ then (n+2*i+1,x.2) else (x.1,n+2*i)
def ladderName (m k i:ℕ) (v:Fin 14):ℕ:=m+4*k+14*i+v.val
def ladderArc (n k:ℕ) (a b:Arc) (i:ℕ) (v:Fin 14):Arc:=
  xorEnds (n+2*k+8*i) (fromArc n a i) (toArc n b k i) v

inductive Form:ℕ→Arc→Prop
  | kept (e:W.E) (na:e≠a) (nb:e≠b) (clean:∀i<es.length,e≠tr a es i):
    Form (P.view.e e) (host P e)
  | cut (i:Fin es.length) (exit_:Bool):
    Form (splitName P.code.m i.val exit_) (splitArc P.code.n i.val (host P (tr a es i.val)) exit_)
  | ladder (i:Fin (es.length+1)) (v:Fin 14):
    Form (ladderName P.code.m es.length i.val v) (ladderArc P.code.n es.length (host P a) (host P b) i.val v)

variable (ne:a≠b) (fresh_:Fresh (tr a es) es.length)
variable (na:∀i<es.length,tr a es i≠a) (nb:∀i<es.length,tr a es i≠b)

abbrev deck:=(deckCode (allCode P.view) (tr a es) es.length)
abbrev line:=Passage.line es.length a b ne
abbrev bank:=compileCode (deck P a es) (line a b es ne)
theorem slots:(bank P a b es ne).m=P.code.m+4*es.length+14*(es.length+1):=by
  rw [bank,compiled_slots,deck,deck_slots];simp only [line,Passage.line,List.length_ofFn];rfl

include na nb in
theorem blocked (u:ℕ) (early:u<P.code.m+4*es.length) (alive:(bank P a b es ne).active u=true):
    (deck P a es).active u=true ∧ ∀i:Fin (es.length+1),u≠(row P.code.m (P.view.e a) (P.view.e b) es.length i).1 ∧
    u≠(row P.code.m (P.view.e a) (P.view.e b) es.length i).2:=by
  have below:u<(deck P a es).m:=by rw [deck,deck_slots];exact early
  obtain ⟨on_,clear⟩:=line_clear (deck P a es) (line a b es ne) _ below alive
  refine ⟨on_,fun i=>clear _ ?_⟩
  rw [line,deck,line_coords (allView P.view) _ _ _ ne _ na nb]
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

include fresh_ na nb in
theorem old_form (u:ℕ) (past:u<P.code.m) (alive:(bank P a b es ne).active u=true):
    Form P a b es u (ends (bank P a b es ne) u):=by
  have small:u<(deck P a es).m:=by rw [deck,deck_slots];change u<P.code.m+4*es.length;omega
  obtain ⟨on_,free⟩:=blocked P a b es ne na nb u (by omega) alive
  obtain ⟨initial,unhit⟩:=deck_clear (allView P.view) (tr a es) es.length u past fresh_ on_
  obtain ⟨e,h⟩:=P.full.edges u past initial
  have left_:u≠P.view.e a:=by simpa only [row,firstSlot,Fin.val_zero,if_pos rfl] using (free 0).1
  have right_:u≠P.view.e b:=by simpa only [row,lastSlot,Fin.val_last,if_pos rfl] using (free (Fin.last es.length)).2
  have kept:=Form.kept (P:=P) (a:=a) (b:=b) (es:=es) e
    (fun eq=>left_ (h.symm.trans (congrArg P.view.e eq))) (fun eq=>right_ (h.symm.trans (congrArg P.view.e eq)))
    (fun i hi eq=>unhit i hi (h.symm.trans (congrArg P.view.e eq)))
  rw [line_old _ _ _ small,deck_old (allCode P.view) _ _ _ past]
  change Form P a b es u (ends P.code u)
  rw [←h,host_eq];exact kept

include fresh_ na nb in
theorem cut_form (u:ℕ) (after_:P.code.m≤u) (early:u<P.code.m+4*es.length) (alive:(bank P a b es ne).active u=true):
    Form P a b es u (ends (bank P a b es ne) u):=by
  let i:Fin es.length:=⟨(u-P.code.m)/4,by omega⟩
  let r:Fin 4:=⟨(u-P.code.m)%4,Nat.mod_lt _ (by decide)⟩
  have id_:u=P.code.m+4*i.val+r.val:=by dsimp [i,r];omega
  have no:= (blocked P a b es ne na nb u early alive).2
  have n1:u≠P.code.m+4*i.val+1:=by
    have a: u≠(if i.val=es.length then P.view.e b else P.code.m+4*i.val+1):=(no i.castSucc).2
    simpa only [if_neg (Nat.ne_of_lt i.isLt)] using a
  have n2:u≠P.code.m+4*i.val+2:=by
    simpa only [row,firstSlot,Fin.val_succ,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] using (no i.succ).1
  have ex:r.val=0 ∨ r.val=3:=by have:=r.isLt;omega
  have small:u<(deck P a es).m:=by rw [deck,deck_slots];exact early
  have read:=deck_new (allView P.view) (tr a es) es.length i.val i.isLt fresh_ r
  change ends (deck P a es) (P.code.m+4*i.val+r.val)=splitEnds (P.code.n+2*i.val) (ends P.code (P.view.e (tr a es i.val))) r at read
  rw [host_eq] at read
  rw [line_old _ _ _ small,id_,read]
  rcases ex with h|h
  · have z:r=0:=Fin.ext h;rw [z];exact Form.cut i false
  · have z:r=3:=Fin.ext h;rw [z];exact Form.cut i true

include fresh_ na nb in
theorem xor_read (i:Fin (es.length+1)) (v:Fin 14):
    ends (bank P a b es ne) (ladderName P.code.m es.length i.val v)=ladderArc P.code.n es.length (host P a) (host P b) i.val v:=by
  let C:=deck P a es;let qs:=line a b es ne
  have coords:coordinates C qs=List.ofFn (row P.code.m (P.view.e a) (P.view.e b) es.length):=
    line_coords (allView P.view) (tr a es) a b ne es.length na nb
  have m_:C.m=P.code.m+4*es.length:=deck_slots _ _ _
  have n_:C.n=P.code.n+2*es.length:=deck_vertices _ _ _
  have len:qs.length=es.length+1:=List.length_ofFn
  have bound:∀x∈coordinates C qs,x.1<C.m ∧ x.2<C.m:=by
    intro x hx;rw [coords] at hx;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx;rw [m_];exact row_lt (P.view.e_lt a) (P.view.e_lt b) _
  have h:=line_new C qs i.val (by rw [len];exact i.isLt) bound v
  have sel:(coordinates C qs).getD i.val (0,0)=row P.code.m (P.view.e a) (P.view.e b) es.length i:=by
    rw [coords,request_at _ _ _ (by rw [List.length_ofFn];exact i.isLt),List.getElem_ofFn]
  dsimp only at h
  rw [sel,m_,n_] at h
  have l:=left_end (allView P.view) (tr a es) _ fresh_ (P.view.e a) (P.view.e_lt a) i
  have r:=right_end (allView P.view) (tr a es) _ fresh_ (P.view.e b) (P.view.e_lt b) i
  change ends C (firstSlot P.code.m (P.view.e a) i.val)=fromArc P.code.n (ends P.code (P.view.e a)) i.val at l
  change ends C (lastSlot P.code.m (P.view.e b) es.length i.val)=toArc P.code.n (ends P.code (P.view.e b)) es.length i.val at r
  change ends (compileCode C qs) _=xorEnds _ (ends C (firstSlot _ _ _)) (ends C (lastSlot _ _ _ _)) v at h
  rw [l,r,host_eq,host_eq] at h;exact h

include fresh_ na nb in
theorem inventory (u:ℕ) (bound:u<(bank P a b es ne).m) (alive:(bank P a b es ne).active u=true):
    Form P a b es u (ends (bank P a b es ne) u):=by
  by_cases h:u<P.code.m
  · exact old_form P a b es ne fresh_ na nb u h alive
  by_cases j:u<P.code.m+4*es.length
  · exact cut_form P a b es ne fresh_ na nb u (Nat.le_of_not_gt h) j alive
  rw [slots] at bound
  let i:Fin (es.length+1):=⟨(u-(P.code.m+4*es.length))/14,by omega⟩
  let v:Fin 14:=⟨(u-(P.code.m+4*es.length))%14,Nat.mod_lt _ (by decide)⟩
  have id_:u=ladderName P.code.m es.length i.val v:=by dsimp [i,v,ladderName];omega
  rw [id_,xor_read P a b es ne fresh_ na nb]
  exact .ladder i v
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.ArcBank
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.ArcBank.inventory
