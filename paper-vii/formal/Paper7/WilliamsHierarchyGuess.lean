import Paper7.WilliamsHierarchyControl
import Paper7.CircuitLanguageExactWidthSharpCells

/-! A one-tape nondeterministic pass overwrites the occupied leading
ones with arbitrary bits, leaves the delimiter and remaining input
intact and returns the head to zero. The presence lane is preserved. -/
namespace Paper7.WilliamsHierarchy.Guess
open WordSimulation.MultiTape CircuitLanguages.Preparation.CountCompiler.Sharp NativeDfsControl.Files
def state (back done_:Bool):Fin 2→Bool:=![back,done_]
def forward:=state false false
def rev:=state true false
def last:=state true true
def act (s:Fin 2→Bool) (dir:Fin 3) (v:Query 2 1 2→Bool) (w:Option Bool):Action 2 1 2:=
  ⟨s,fun _ h=>w.elim (v (.inr (0,h))) (fun b=>occupied b h),fun _=>dir⟩
def cmd (b:Bool) (v:Query 2 1 2→Bool):Option (Action 2 1 2):=
  if v (.inl 1) then none else if v (.inl 0) then
    if v (.inr (0,1)) then some (act rev 0 v none) else some (act last 2 v none)
  else if v (.inr (0,0)) then some (act forward 2 v (some b)) else some (act rev 0 v none)
def table (b:Bool):Machine 2 1 2:=⟨Vector.ofFn (fun i=>cmd b (decodeKey i))⟩
def device:Device 2 1 where
  table:=table
  together i:=by
    change ((Vector.ofFn _)[i.val]:Option _).isSome=((Vector.ofFn _)[i.val]:Option _).isSome
    rw [Vector.getElem_ofFn,Vector.getElem_ofFn];unfold cmd;split_ifs <;>rfl
def view (s:Fin 2→Bool) (p:ℤ) (W:Word):Config 2 1 2:=⟨s,fun _=>p,fun _=>wordCell W⟩
theorem fetched (b:Bool) (C:Config 2 1 2):(device.table b).table[code (read C)]=cmd b (read C):=by
  change (Vector.ofFn _)[(code (read C)).val]=_;rw [Vector.getElem_ofFn,decode_code]
theorem emit (s s':Fin 2→Bool) (p:ℤ) (W W':Word) (d:Fin 3) (w:Option Bool)
    (write_:alter W p w=wordCell W'):
    applyAction (act s' d (read (view s p W)) w) (view s p W)=view s' (p+displacement d) W':=by
  apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,rfl,?_⟩;funext i z h
  have eq:=congrFun (congrFun write_ z) h
  by_cases pos:z=p
  · subst z;cases w <;>simpa [act,applyAction,view,alter,WordSimulation.MultiTape.read] using eq
  · simpa [act,applyAction,view,alter,WordSimulation.MultiTape.read,pos] using eq
theorem next (l r:Word) (b:Bool):
    step (device.table b) (view forward (l.length:ℤ) (l++true::r))=view forward ((l.length:ℤ)+1) (l++b::r):=by
  let c:=view forward (l.length:ℤ) (l++true::r)
  have bit:WordSimulation.MultiTape.read c (.inr (0,0))=true:=by change wordCell (l++true::r) (l.length:ℤ) 0=true;rw [cell_here];rfl
  have rule:cmd b (read c)=some (act forward 2 (read c) (some b)):=by
    change (if false=true then _ else if false=true then _ else if WordSimulation.MultiTape.read c (.inr (0,0))=true then _ else _)=_;rw [bit];rfl
  change step _ c=_;rw [step,result,fetched,rule,Option.getD_some]
  exact emit _ _ _ _ _ 2 _ (replace_cell ..)
theorem turn (l r:Word) (b:Bool):
    step (device.table b) (view forward (l.length:ℤ) (l++false::r))=view rev ((l.length:ℤ)-1) (l++false::r):=by
  let c:=view forward (l.length:ℤ) (l++false::r)
  have bit:WordSimulation.MultiTape.read c (.inr (0,0))=false:=by change wordCell (l++false::r) (l.length:ℤ) 0=false;rw [cell_here];rfl
  have rule:cmd b (read c)=some (act rev 0 (read c) none):=by
    change (if false=true then _ else if false=true then _ else if WordSimulation.MultiTape.read c (.inr (0,0))=true then _ else _)=_;rw [bit];rfl
  change step _ c=_;rw [step,result,fetched,rule,Option.getD_some]
  exact emit _ _ _ _ _ 0 _ (keep ..)
theorem retreat (W:Word) (p:ℕ) (h:p<W.length) (b:Bool):
    step (device.table b) (view rev (p:ℤ) W)=view rev ((p:ℤ)-1) W:=by
  let c:=view rev (p:ℤ) W
  have bit:WordSimulation.MultiTape.read c (.inr (0,1))=true:=by change wordCell W (p:ℤ) 1=true;rw [inside_cell W p h];rfl
  have rule:cmd b (read c)=some (act rev 0 (read c) none):=by
    change (if false=true then _ else if true=true then (if WordSimulation.MultiTape.read c (.inr (0,1))=true then _ else _) else _)=_;rw [bit];rfl
  change step _ c=_;rw [step,result,fetched,rule,Option.getD_some];exact emit _ _ _ _ _ 0 _ (keep ..)
theorem home (W:Word) (b:Bool):step (device.table b) (view rev (-1) W)=view last 0 W:=by
  let c:=view rev (-1) W
  have rule:cmd b (read c)=some (act last 2 (read c) none):=rfl
  change step _ c=_;rw [step,result,fetched,rule,Option.getD_some];exact emit _ _ _ _ _ 2 _ (keep ..)
theorem stops (b:Bool) (W:Word): (device.table b).table[code (read (view last 0 W))]=none:=by rw [fetched];rfl
end Paper7.WilliamsHierarchy.Guess
#print axioms Paper7.WilliamsHierarchy.Guess.next
#print axioms Paper7.WilliamsHierarchy.Guess.home
