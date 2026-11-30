import NativeLiveHigh
import Paper7.NativeDfsComparedFields

namespace SharpETH.Compact.NativeIncidenceEnvelope
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeHighTerm (mask Term exact_term)
open NativeSupportNormalize (records records_cons)
open SharpUpper.Canonical (serial pair_length)
open SharpUpper.Canonical.Loop (computes_trajectory)

structure Join where
  n : Nat
  a : Finset (Fin n)
  b : Finset (Fin n)

def Join.raw (s : Join) := pair (mask s.a) (mask s.b)

private theorem inv_mask {n : Nat} (x : Finset (Fin n)) :
    (mask x).flatMap (fun b=>[!b])=mask (Finset.univ\x) := by
  rw [←List.map_eq_flatMap]
  apply List.ext_getElem
  · simp [mask]
  · intro i _ hi
    simp only [mask,List.getElem_map,List.getElem_ofFn,Finset.mem_sdiff,Finset.mem_univ,true_and]
    by_cases h : (⟨i,by simpa [mask] using hi⟩ : Fin n)∈x <;> simp [h]

theorem actual_union : Computes Join.raw (fun s=>mask (s.a∪s.b)) := by
  let src := Join.raw
  let p := copy src
  let x := p.first
  let y := p.second
  have inv := (y.then_ (substitute (fun s : Join=>mask s.b) (fun b=>[!b]))).congr
    (fun s=>inv_mask s.b)
  have blank : Prints src (fun s=>mask (∅ : Finset (Fin s.n))) := by
    apply (x.then_ (substitute (fun s : Join=>mask s.a) (fun _=>[false]))).congr
    intro s
    simp [mask,List.ofFn_eq_map,←List.map_eq_flatMap]
  let q := fun s : Join=>Term.mk s.n s.a ∅ (Finset.univ\s.b)
  have same := (x.both (blank.both inv)).computes.then_ (exact_term.reindex q)
  let d := fun s : Join=>mask ((Finset.univ\s.b)\s.a)
  let bad := fun s : Join=>decide (¬Disjoint (Finset.univ\s.b) (∅ : Finset (Fin s.n)))
  have comp : Computes src d := same.then_ (dropOne bad d).computes
  have back := comp.then_ (substitute d (fun b=>[!b])).computes
  apply back.congr
  intro s
  change (mask ((Finset.univ\s.b)\s.a)).flatMap (fun b=>[!b])=_
  rw [inv_mask]
  congr 1
  ext i
  by_cases ha:i∈s.a <;> by_cases hb:i∈s.b <;> simp [Finset.mem_sdiff,ha,hb]

structure Row where
  n : Nat
  ts : List (Finset (Fin n))

def Row.file (a : Row) := pair (tally a.n) (records a.ts)

def scope {n : Nat} (ts : List (Finset (Fin n))) : Finset (Fin n) :=
  ts.foldl (· ∪ ·) ∅

structure Tick where
  a : Row
  seen : Finset (Fin a.n)

def Tick.file (s : Tick) := pair (mask s.seen) (records s.a.ts)
def Tick.key (s : Tick) := s.a.ts.headD ∅
def Tick.advance (s : Tick) : Tick :=
  if s.a.ts.isEmpty then s else ⟨⟨s.a.n,s.a.ts.tail⟩,s.seen∪s.key⟩

private theorem plen (a b : List Bool) : (pair a b).length=2*a.length+1+b.length :=
  pair_length a b

private theorem nil_ {n : Nat} (ts : List (Finset (Fin n))) :
    (records ts).length=0 ↔ ts=[] := by
  cases ts with
  | nil => simp [records,serial]
  | cons t l => simp [records_cons,plen]

theorem step : Computes (fun s : Tick=>false::s.file)
    (fun s=>s.a.ts.isEmpty::s.advance.file) := by
  let src := fun s : Tick=>false::s.file
  have raw : Prints src Tick.file := dropOne (fun _=>false) Tick.file
  let seen := raw.first
  let todo := raw.second
  have empty : Prints src (fun s=>[s.a.ts.isEmpty]) := by
    apply (todo.ifEmpty (constant src [true]) (constant src [false])).congr
    intro s
    change (if (records s.a.ts).length=0 then [true] else [false])=[s.a.ts.isEmpty]
    simp only [nil_]
    cases s.a.ts <;> rfl
  have zeros : Prints src (fun s=>mask (∅ : Finset (Fin s.a.n))) := by
    apply (seen.then_ (substitute (fun s : Tick=>mask s.seen) (fun _=>[false]))).congr
    intro s
    simp [mask,List.ofFn_eq_map,←List.map_eq_flatMap]
  have pad : Prints src (fun s=>pair (mask s.key) (records s.a.ts.tail)) := by
    apply (todo.ifEmpty (zeros.both (constant src [])) todo).congr
    intro s
    cases h:s.a.ts with
    | nil => simp [h,Tick.key,records,serial]
    | cons x xs =>
      have ne : (records (x::xs)).length≠0 := fun no=>List.cons_ne_nil _ _ ((nil_ _).mp no)
      change (if (records (x::xs)).length=0 then _ else records (x::xs))=_
      rw [if_neg ne]
      simp [Tick.key,h,records_cons]
  let j := fun s : Tick=>Join.mk s.a.n s.seen s.key
  have join := (seen.both pad.first).computes.then_ (actual_union.reindex j)
  have live := join.both pad.second.computes
  apply (empty.computes.append (SharpUpper.Canonical.Loop.Computes.selectEmpty
    todo.computes raw.computes live)).congr
  intro s
  cases h:s.a.ts with
  | nil => rw [if_pos ((nil_ _).mpr rfl),Tick.advance,if_pos (by simp [h]),List.singleton_append]
  | cons x xs =>
    have ne : (records (x::xs)).length≠0 := fun no=>List.cons_ne_nil _ _ ((nil_ _).mp no)
    rw [if_neg ne,Tick.advance,if_neg (by simp [h])]
    simp only [Tick.file,h,List.singleton_append,Function.comp_apply,j]

def Row.state (a : Row) (j : Nat) : Tick := ⟨⟨a.n,a.ts.drop j⟩,scope (a.ts.take j)⟩

private theorem advances (a : Row) (j : Nat) : (a.state j).advance=a.state (j+1) := by
  by_cases h:j<a.ts.length
  · have e := List.drop_eq_getElem_cons h
    have he : (a.state j).a.ts.isEmpty=false := by change (a.ts.drop j).isEmpty=false; rw [e];rfl
    rw [Tick.advance,if_neg (by simp [he])]
    change Tick.mk ⟨a.n,(a.ts.drop j).tail⟩
      (scope (a.ts.take j)∪(a.ts.drop j).headD ∅) = _
    rw [e]
    unfold Row.state
    rw [List.take_succ_eq_append_getElem h]
    simp only [scope,List.foldl_append,List.foldl_cons,List.foldl_nil,List.headD_cons,List.tail_cons]
  · have le : a.ts.length≤j := Nat.le_of_not_gt h
    have e : (a.state j).a.ts.isEmpty=true := by change (a.ts.drop j).isEmpty=true; rw [List.drop_eq_nil_iff.mpr le];rfl
    rw [Tick.advance,if_pos e]
    simp [Row.state,List.drop_eq_nil_iff.mpr le,List.drop_eq_nil_iff.mpr (Nat.le_succ_of_le le),
      List.take_of_length_le le,List.take_of_length_le (Nat.le_succ_of_le le)]

private theorem rec_size {n : Nat} (ts : List (Finset (Fin n))) :
    (records ts).length=ts.length*(2*n+1) := by
  induction ts with
  | nil => simp [records,serial]
  | cons x xs ih => simp [records_cons,plen,mask,ih,Nat.succ_mul,Nat.add_comm]

theorem computes_scope : Computes Row.file (fun a=>mask (scope a.ts)) := by
  let N := fun a : Row=>a.ts.length+1
  let xs := fun (a : Row) j=>(a.state j).file
  have tick : Computes (fun p : Σ a,Fin (N a)=>false::xs p.1 p.2.val)
      (fun p=>decide (p.2.val+1=N p.1)::xs p.1 (p.2.val+1)) := by
    apply (step.reindex (fun p : Σ a,Fin (N a)=>p.1.state p.2.val)).congr
    intro ⟨a,j⟩
    change (a.state j.val).a.ts.isEmpty::(a.state j.val).advance.file = _
    rw [advances]
    congr 1
    rw [Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq]
    change a.ts.drop j.val=[] ↔ j.val+1=N a
    rw [List.drop_eq_nil_iff]
    have hj:=j.isLt
    dsimp [N] at *
    omega
  have xsize (a : Row) (i : Nat) : (xs a i).length=2*a.n+1+(a.ts.drop i).length*(2*a.n+1) := by
    simp only [xs,Row.state,Tick.file,plen,mask,List.length_ofFn,rec_size]
  have go := computes_trajectory N xs (fun _=>Nat.zero_lt_succ _) (B:=1) (e:=1)
    (by
      intro a
      have h : a.ts.length≤a.ts.length*(2*a.n+1) := Nat.le_mul_of_pos_right _ (by omega)
      simp only [N,xsize,List.drop_zero,one_mul,pow_one]
      omega) (by
      intro a j _
      have h:=Nat.mul_le_mul_right (2*a.n+1) (show (a.ts.drop j).length≤a.ts.length by simp)
      simp only [xsize,List.drop_zero,one_mul,pow_one]
      omega) tick
  let raw := copy Row.file
  have init : Prints Row.file (fun a=>xs a 0) := by
    apply (((raw.first.then_ (substitute (fun a : Row=>tally a.n) (fun _=>[false])))).both raw.second).congr
    intro a
    simp [xs,Row.state,Tick.file,scope,mask,tally,List.ofFn_eq_map,←List.map_eq_flatMap]
  have readout : Prints (fun a=>xs a (N a)) (fun a=>mask (scope a.ts)) := by
    apply ((copy (fun a=>xs a (N a))).first).congr
    intro a
    simp [N,Row.state,List.take_of_length_le (Nat.le_succ _)]
  exact (init.computes.then_ go).then_ readout.computes

theorem scope_mem {n : Nat} (ts : List (Finset (Fin n))) (i : Fin n) :
    i∈scope ts ↔ ∃ t∈ts,i∈t := by
  have auxiliary (l : List (Finset (Fin n))) (X : Finset (Fin n)) :
      i∈l.foldl (· ∪ ·) X ↔ i∈X ∨ ∃ t∈l,i∈t := by
    induction l generalizing X with
    | nil => simp
    | cons t l ih => simp [List.foldl,ih,Finset.mem_union,or_assoc]
  simpa [scope] using auxiliary ts ∅

def Row.packet (a : Row) := pair (mask (scope a.ts)) a.file

/-- Writes the generated incidence mask beside the unchanged exact
monomial records. A downstream group constructor need not be told a
scope set and cannot mistake that scope for a polynomial. -/
theorem computes_incidence_packet : Computes Row.file Row.packet :=
  computes_scope.both (copy Row.file).computes

#print axioms actual_union
#print axioms computes_scope
#print axioms scope_mem
#print axioms computes_incidence_packet
end SharpETH.Compact.NativeIncidenceEnvelope


