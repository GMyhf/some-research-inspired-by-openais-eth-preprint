import Paper7.WordMultiTapeTableauEnumeration

/-! Every scheduled row is checked against the actual source state.
The order guarantees that each expression reads strictly preceding
addresses, including the finite command bits before the following state. -/
namespace Paper7.WordSimulation.MultiTape.UniformTableau
open CounterCode.Stmt.Emitter BooleanTree

def correctAt (m : ℤ→Bool) (a : Assignment):=a.expr.above a.dst ∧ a.expr.value m=m a.dst

theorem column_tasks (q k B : ℕ) (b W : Term d) (regs : Fin q→Formula d) (cells : Lane k B→Formula (d+1)) (v : Fin d→ℕ)
    (P : Assignment→Prop)
    (rc : ∀r,P ⟨b.eval v+r.val,(regs r).tree v⟩)
    (lc : ∀l (i : Fin (W.eval v)),P ⟨laneLoc q (b.eval v) (W.eval v) l i.val,(cells l).tree (extend v i.val)⟩) :
    ∀a∈(columns q k B b W regs cells).tasks v,P a:=by
  intro z h
  rcases List.mem_append.mp h with reg|lane
  · rw [group_tasks] at reg
    obtain ⟨i,_,h⟩:=List.mem_flatMap.mp reg
    obtain rfl:=List.mem_singleton.mp h
    exact rc i
  · rw [group_tasks] at lane
    obtain ⟨l,_,a⟩:=List.mem_flatMap.mp lane
    obtain ⟨i,small,h⟩:=List.mem_flatMap.mp a
    obtain rfl:=List.mem_singleton.mp h
    simpa only [lane_value,Term.lifted,Term.eval,extend,Fin.lastCases_last] using lc ((laneCode k B).symm l) ⟨i,List.mem_range.mp small⟩

theorem command_tasks (M : Machine q k B) (b W : Term d) (v : Fin d→ℕ) (P : Assignment→Prop)
    (all_ : ∀a : Answer q k B,P ⟨actionLoc (b.eval v) (W.eval v) a,(command M b W a).tree v⟩) :
    ∀a∈(commands M b W).tasks v,P a:=by
  intro a h
  rw [commands,group_tasks] at h
  obtain ⟨j,_,h⟩:=List.mem_flatMap.mp h;obtain rfl:=List.mem_singleton.mp h
  simpa only [act_value] using all_ ((answerCode q k B).symm j)

theorem checked_commands (M : Machine q k B) (S : Config q k B) (x : Fin n→Bool) (o : ℤ)
    (b W : Term d) (v : Fin d→ℕ) (t : ℕ)
    (index_ : b.eval v=rowBase n t q k B (W.eval v)) (vis : Visible o (W.eval v) (MultiTape.run M S t)) :
    ∀a∈(commands M b W).tasks v,correctAt (model M S o x (W.eval v)) a:=by
  apply command_tasks
  intro a
  let m:=model M S o x (W.eval v)
  have src : content (b.eval v) (W.eval v) m o (MultiTape.run M S t):=by rw [index_];intro c;exact col_model M S o x _ t c 
  have semantics:=command_read M b W a v m o _ src vis
  have target : m (actionLoc (b.eval v) (W.eval v) a)=actionBits (result M (code (read (MultiTape.run M S t)))) a:=by
    rw [index_];exact act_model ..
  have le : b.eval v+count q k B (W.eval v)≤actionLoc (b.eval v) (W.eval v) a:=by dsimp [actionLoc];omega
  exact ⟨Expr.increase _ le (command_safe M b W a v),semantics.trans target.symm⟩

def nextCols (q k B : ℕ) (old new_ W : Term d):=
  columns q k B new_ W (newReg k B old W) (fun l=>newLane q old.up W.up (.var (Fin.last d)) l)

theorem checked_next (M : Machine q k B) (S : Config q k B) (x : Fin n→Bool) (o : ℤ)
    (b next W : Term d) (v : Fin d→ℕ) (t : ℕ)
    (index_ : b.eval v=rowBase n t q k B (W.eval v)) (indexNext : next.eval v=rowBase n (t+1) q k B (W.eval v))
    (vis : Visible o (W.eval v) (MultiTape.run M S t)) :
    ∀a∈(nextCols q k B b next W).tasks v,correctAt (model M S o x (W.eval v)) a:=by
  let w:=W.eval v
  let C:=MultiTape.run M S t
  let cmd:=result M (code (read C))
  let m:=model M S o x w
  have delta : b.eval v+stride q k B w=next.eval v:=by
    rw [index_,indexNext];dsimp [rowBase,w];rw [Nat.succ_mul];omega
  have src : content (b.eval v) w m o C:=by rw [index_];intro c;exact col_model M S o x _ t c
  have act (z : Answer q k B) : m (actionLoc (b.eval v) w z)=actionBits cmd z:=by rw [index_];exact act_model ..
  apply column_tasks
  · intro r
    have tar:=col_model M S o x w (t+1) (.inl r)
    rw [←indexNext,reg_loc] at tar
    have val:=new_reg b W v r m C cmd act
    have safe:=new_reg_safe k B b W v r
    exact ⟨Expr.increase _ (delta.le.trans (Nat.le_add_right ..)) safe,val.trans tar.symm⟩
  · intro l i
    let ev:=extend v i.val
    have ew : W.up.eval ev=w:=Term.lifted ..
    have eb : b.up.eval ev=b.eval v:=Term.lifted ..
    let ix : Fin (W.up.eval ev):=⟨i.val,by rw [ew];exact i.isLt⟩
    have idx : (Term.var (Fin.last d)).eval ev=ix.val:=by simp [Term.eval,ev,extend,ix]
    have input_ : content (b.up.eval ev) (W.up.eval ev) m o C:=by rw [ew,eb];exact src
    have answer (z : Answer q k B) : m (actionLoc (b.up.eval ev) (W.up.eval ev) z)=actionBits cmd z:=by rw [ew,eb];exact act z
    have live : Visible o (W.up.eval ev) C:=by rw [ew];exact vis
    have val:=new_lane b.up W.up _ ev ix idx l m o C cmd input_ answer live
    have safe:=new_lane_safe q b.up W.up _ ev ix idx l
    have tar:=col_model M S o x w (t+1) (.inr (l,i))
    rw [←indexNext,lane_loc] at tar
    have low : b.up.eval ev+stride q k B (W.up.eval ev)≤laneLoc q (next.eval v) w l i.val:=by
      rw [eb,ew,delta];exact Nat.le_add_right ..
    refine ⟨Expr.increase _ low safe,val.trans ?_⟩
    rcases l with j|⟨j,h⟩ <;> exact tar.symm

end Paper7.WordSimulation.MultiTape.UniformTableau
#print axioms Paper7.WordSimulation.MultiTape.UniformTableau.checked_next
