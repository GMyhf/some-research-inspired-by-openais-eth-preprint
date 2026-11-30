import NativeLiveDomain

namespace SharpETH.Compact.LiveDomain
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeHighTerm (mask)
open NativeSupportNormalize (records records_append records_cons)
open SharpUpper.Canonical (serial pair_length)
open SharpUpper.Canonical.Loop (computes_trajectory serial_bound)

structure Row where
  n : Nat
  H : Finset (Fin n)
  ts : List (Finset (Fin n))

def Row.input (a : Row) := pair (List.ofFn (free a.H)) (records a.ts)
def Row.out (a : Row) := records (a.ts.map (project a.H))

structure Tick where
  a : Row
  acc : List Bool

def Tick.src (s : Tick) := pair s.a.input s.acc
def Tick.term (s : Tick) : Job := ⟨s.a.n,s.a.H,s.a.ts.headD ∅⟩
def Tick.advance (s : Tick) : Tick :=
  if s.a.ts.isEmpty then s else
    ⟨⟨s.a.n,s.a.H,s.a.ts.tail⟩,s.acc++records [project s.a.H (s.a.ts.headD ∅)]⟩

private theorem len (a b : List Bool) : (pair a b).length=2*a.length+1+b.length :=
  pair_length a b

private theorem rec_nil {n : Nat} (l : List (Finset (Fin n))) :
    (records l).length=0 ↔ l=[] := by
  cases l with
  | nil => simp [records,serial]
  | cons x xs => simp [records_cons,len]

theorem row_step : Computes (fun s : Tick=>false::s.src)
    (fun s=>s.a.ts.isEmpty::s.advance.src) := by
  let src := fun s : Tick=>false::s.src
  have p : Prints src Tick.src := dropOne (fun _=>false) Tick.src
  let sel := p.first.first
  let rows := p.first.second
  let acc := p.second
  have stop : Prints src (fun s=>[s.a.ts.isEmpty]) := by
    apply (rows.ifEmpty (constant src [true]) (constant src [false])).congr
    intro a
    change (if (records a.a.ts).length=0 then [true] else [false])=[a.a.ts.isEmpty]
    simp only [rec_nil]
    cases a.a.ts <;> rfl
  have pad : Prints src (fun s=>pair (mask s.term.S) (records s.a.ts.tail)) := by
    have blank : Prints src (fun s=>mask (∅ : Finset (Fin s.a.n))) := by
      apply (sel.then_ (substitute (fun s : Tick=>List.ofFn (free s.a.H)) (fun _=>[false]))).congr
      intro s
      simp [mask,List.ofFn_eq_map,←List.map_eq_flatMap]
    apply (rows.ifEmpty (blank.both (constant src [])) rows).congr
    intro s
    cases h:s.a.ts with
    | nil => simp [h,Tick.term,records,serial]
    | cons x xs =>
      have ne : (records (x::xs)).length≠0 := fun h=>List.cons_ne_nil _ _ ((rec_nil _).mp h)
      change (if (records (x::xs)).length=0 then _ else records (x::xs))=_
      rw [if_neg ne]
      simp [Tick.term,h,records_cons]
  have term := (sel.both pad.first).then_ (actual_term.reindex Tick.term)
  have stamped := (term.both (constant src [])).congr
    (show ∀ s : Tick, pair (s.term.out) []=records [project s.a.H (s.a.ts.headD ∅)] by
      intro s;rw [records_cons];rfl)
  have live := (sel.both pad.second).both (acc.append stamped)
  apply (stop.computes.append (SharpUpper.Canonical.Loop.Computes.selectEmpty
    rows.computes p.computes live.computes)).congr
  intro s
  cases h:s.a.ts with
  | nil => rw [if_pos ((rec_nil _).mpr rfl),Tick.advance,if_pos (by simp [h]),List.singleton_append]
  | cons x xs =>
    have ne : (records (x::xs)).length≠0 := fun h=>List.cons_ne_nil _ _ ((rec_nil _).mp h)
    rw [if_neg ne,Tick.advance,if_neg (by simp [h])]
    simp only [Tick.src,Row.input,h,List.singleton_append]

def Row.stage (a : Row) (j : Nat) : Tick :=
  ⟨⟨a.n,a.H,a.ts.drop j⟩,records ((a.ts.take j).map (project a.H))⟩

private theorem advances (a : Row) (j : Nat) : (a.stage j).advance=a.stage (j+1) := by
  by_cases h : j<a.ts.length
  · have e := List.drop_eq_getElem_cons h
    have he : (a.stage j).a.ts.isEmpty=false := by change (a.ts.drop j).isEmpty=false;rw [e];rfl
    rw [Tick.advance,if_neg (by simp [he])]
    change Tick.mk ⟨a.n,a.H,(a.ts.drop j).tail⟩
      (records ((a.ts.take j).map (project a.H))++records [project a.H ((a.ts.drop j).headD ∅)]) = _
    rw [e]
    unfold Row.stage
    rw [List.take_succ_eq_append_getElem h,List.map_append,records_append]
    rfl
  · have le : a.ts.length≤j := Nat.le_of_not_gt h
    have e : (a.stage j).a.ts.isEmpty=true := by change (a.ts.drop j).isEmpty=true;rw [List.drop_eq_nil_iff.mpr le];rfl
    rw [Tick.advance,if_pos e]
    simp [Row.stage,List.drop_eq_nil_iff.mpr le,List.drop_eq_nil_iff.mpr (Nat.le_succ_of_le le),
      List.take_of_length_le le,List.take_of_length_le (Nat.le_succ_of_le le)]

private theorem size {n : Nat} (ts : List (Finset (Fin n))) :
    (records ts).length=ts.length*(2*n+1) := by
  induction ts with
  | nil => simp [records,serial]
  | cons x xs ih => simp [records_cons,len,mask,ih,Nat.succ_mul,Nat.add_comm]

private theorem stageBound (a : Row) (j : Nat) :
    (a.stage j).src.length≤2*(a.stage 0).src.length+2 := by
  have h : (Paper7.NativePhysicalSlots.slots (free a.H)).length≤a.n :=
    Paper7.NativePhysicalSlots.count _
  have t : (a.ts.take j).length≤a.ts.length := by simp
  have d : (a.ts.drop j).length≤a.ts.length := by simp
  have u := Nat.mul_le_mul t (show 2*(Paper7.NativePhysicalSlots.slots (free a.H)).length+1≤2*a.n+1 by omega)
  have v := Nat.mul_le_mul_right (2*a.n+1) d
  simp only [Row.stage,Tick.src,Row.input,len,List.length_ofFn,size,List.length_map,List.take_zero,
    List.drop_zero,List.length_nil,Nat.zero_mul]
  omega

theorem computes_project : Computes Row.input Row.out := by
  let N := fun a : Row=>a.ts.length+1
  let xs := fun (a : Row) j=>(a.stage j).src
  have tick : Computes (fun p : Σ a,Fin (N a)=>false::xs p.1 p.2.val)
      (fun p=>decide (p.2.val+1=N p.1)::xs p.1 (p.2.val+1)) := by
    apply (row_step.reindex (fun p : Σ a,Fin (N a)=>p.1.stage p.2.val)).congr
    intro ⟨a,j⟩
    change (a.stage j.val).a.ts.isEmpty::(a.stage j.val).advance.src = _
    rw [advances]
    congr 1
    rw [Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq]
    change a.ts.drop j.val=[] ↔ j.val+1=N a
    rw [List.drop_eq_nil_iff]
    have h:=j.isLt
    dsimp [N] at *
    omega
  have mid := computes_trajectory N xs (fun _=>Nat.zero_lt_succ _) (B:=2) (e:=1)
    (by
      intro a
      have h : a.ts.length≤(records a.ts).length := by rw [size];exact Nat.le_mul_of_pos_right _ (by omega)
      simp only [N,xs,Row.stage,Tick.src,Row.input,len,List.drop_zero,pow_one]
      omega) (by intro a j _;simpa [xs,pow_one,Nat.mul_add] using stageBound a j) tick
  have start : Prints Row.input (fun a=>xs a 0) :=
    ((copy Row.input).both (constant Row.input [])).congr (by intro a;rfl)
  have out : Prints (fun a=>xs a (N a)) Row.out := by
    apply (copy (fun a=>xs a (N a))).second.congr
    intro a
    simp [N,Row.stage,Row.out,List.take_of_length_le (Nat.le_succ _)]
  exact (start.computes.then_ mid).then_ out.computes

#print axioms row_step
#print axioms computes_project
end SharpETH.Compact.LiveDomain


