import Paper7.WilliamsHierarchyMachine
import Paper7.WordMultiTapePlacedState

/-! Binary transition pairs can be placed on a fixed bank of tapes
and connected by the ordinary one-tick finite-control handoff. The
resulting table is one of the descriptions read by the universal machine. -/
namespace Paper7.WilliamsHierarchy
open WordSimulation.MultiTape CircuitRace ReductionLanguages NativeDfsControl.Files
structure Device (q k:ℕ) where
  table : Bool→Machine q k 2
  together : ∀i:Fin (2^(q+k*2)),((table false).table[i]).isSome=((table true).table[i]).isSome
namespace Device
def fixed (M:Machine q k 2):Device q k:=⟨fun _=>M,fun _=>rfl⟩
def program (A:Device q k) (start:Fin q→Bool) (accept:Fin q):Program:=⟨⟨q,k,A.table false,start,accept⟩,A.table true⟩
theorem exact_table (A:Device q k) (c:Fin q→Bool) (a:Fin q) (b:Bool):((A.program c a).select b).machine=A.table b:=by
  have e:(Vector.ofFn (fun i=>(A.program c a).row i b))=(A.table b).table:=by
    apply Vector.ext;intro i hi;rw [Vector.getElem_ofFn]
    let j:Fin (2^(q+k*2)):=⟨i,hi⟩
    change ((A.table false).table[j].map (fun a=>if b then (A.table true).table[j].getD a else a))=(A.table b).table[j]
    have sync:=A.together j
    cases left:(A.table false).table[j] <;>cases right:(A.table true).table[j] <;>cases b <;>simp_all
  exact (congrArg Machine.mk e).trans (by cases A.table b;rfl)
def travel (A:Device q k) (s:Config q k 2) (v:Word):Config q k 2:=v.foldl (fun s b=>step (A.table b) s) s
theorem program_travel (A:Device q k) (c:Fin q→Bool) (a:Fin q) (s:Config q k 2) (v:Word):
    (A.program c a).follow s v=A.travel s v:=by
  induction v generalizing s with|nil=>rfl|cons b v ih=>rw [Program.follow,Program.advance,exact_table,ih];rfl
theorem append (A:Device q k) (s:Config q k 2) (v w:Word):A.travel s (v++w)=A.travel (A.travel s v) w:=List.foldl_append
theorem stationary (A:Device q k) (s:Config q k 2) (stop:(A.table false).table[code (read s)]=none) (v:Word):A.travel s v=s:=by
  have h (b:Bool):(A.table b).table[code (read s)]=none:=by
    cases b with|false=>exact stop|true=>
      have sync:=A.together (code (read s));rw [stop] at sync;cases e:(A.table true).table[code (read s)] with
      | none=>rfl
      | some a=>rw [e] at sync;contradiction
  induction v with|nil=>rfl|cons b v ih=>change A.travel (step (A.table b) s) v=s;rw [halted _ _ (h b)];exact ih
theorem deterministic (M:Machine q k 2) (s:Config q k 2) (v:Word):(fixed M).travel s v=run M s v.length:=by
  induction v generalizing s with
  | nil=>rfl
  | cons b v ih=>change (fixed M).travel (step M s) v=_;rw [ih,List.length_cons,Nat.add_comm,run_add];rfl

def sequential (L:Device q k) (R:Device r k) (c:Fin r→Bool):Device (q+r+1) k where
  table b:=Sequential.machine (L.table b) (R.table b) c
  together i:=by
    change ((Vector.ofFn _)[i.val]:Option _).isSome=((Vector.ofFn _)[i.val]:Option _).isSome
    rw [Vector.getElem_ofFn,Vector.getElem_ofFn]
    unfold Sequential.command
    split
    · simpa only [Option.isSome_map] using R.together (code (Sequential.rightQuery (decodeKey i)))
    · rfl
theorem right (L:Device q k) (R:Device r k) (c:Fin r→Bool) (p:Fin q→Bool) (s:Config r k 2) (v:Word):
    (L.sequential R c).travel (Sequential.rightState p s) v=Sequential.rightState p (R.travel s v):=by
  induction v generalizing s with|nil=>rfl|cons b v ih=>
    change (L.sequential R c).travel (step (Sequential.machine _ _ _) _) v=_
    rw [Sequential.step_right,ih];rfl
theorem switch (L:Device q k) (R:Device r k) (c d:Fin r→Bool) (s:Config q k 2) (b:Bool)
    (h:(L.table b).table[code (read s)]=none):
    step ((L.sequential R c).table b) (Sequential.leftState d s)=Sequential.rightState s.register (Sequential.transfer c s):=
  Sequential.switch _ _ _ _ _ h
theorem left (L:Device q k) (R:Device r k) (c d:Fin r→Bool) (s:Config q k 2) (v:Word)
    (active:∀i:Fin v.length,(L.table v[i.val]).table[code (read (L.travel s (v.take i.val)))]≠none):
    (L.sequential R c).travel (Sequential.leftState d s) v=Sequential.leftState d (L.travel s v):=by
  induction v generalizing s with
  | nil=>rfl
  | cons b bs ih=>
    have h:(L.table b).table[code (read s)]≠none:=active ⟨0,Nat.succ_pos _⟩
    change (L.sequential R c).travel (step (Sequential.machine _ _ _) _) bs=_
    rw [Sequential.step_left _ _ _ _ _ h]
    apply ih
    intro j;exact active ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩
theorem stop_right (L:Device q k) (R:Device r k) (c:Fin r→Bool) (p:Fin q→Bool) (s:Config r k 2):
    ((L.sequential R c).table false).table[code (read (Sequential.rightState p s))]=none ↔ (R.table false).table[code (read s)]=none:=by
  change (Sequential.machine _ _ _).table[_]=none ↔ _;rw [Sequential.fetched]
  simp only [Sequential.command,show WordSimulation.MultiTape.read (Sequential.rightState p s) (.inl (Fin.last (q+r)))=true from Sequential.registers_flag ..,
    if_true,Sequential.query_right,Option.map_eq_none_iff]
end Device
end Paper7.WilliamsHierarchy
#print axioms Paper7.WilliamsHierarchy.Device.exact_table
#print axioms Paper7.WilliamsHierarchy.Device.left
#print axioms Paper7.WilliamsHierarchy.Device.right
