import NativeIncidenceEnvelope

namespace SharpETH.Compact.NativeIncidenceEnvelope
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeHighTerm (mask)
open NativeSupportNormalize (records)
open SharpUpper.Canonical (serial pair_length)
open SharpUpper.Canonical.Loop (computes_trajectory serial_bound)

def rowFrames {n : Nat} (rows : List (List (Finset (Fin n)))) := serial (rows.map records)

structure Query where
  n : Nat
  rows : List (List (Finset (Fin n)))

def Query.input (a : Query) := pair (tally a.n) (rowFrames a.rows)

def decorate {n : Nat} (terms : List (Finset (Fin n))) :=
  pair (mask (scope terms)) (records terms)

def Query.out (a : Query) := pair (tally a.n) (serial (a.rows.map decorate))

structure State where
  a : Query
  acc : List Bool

def State.file (s : State) := pair s.a.input s.acc

def State.row (s : State) : Row := ⟨s.a.n,s.a.rows.headD []⟩

def State.advance (s : State) : State :=
  if s.a.rows.isEmpty then s else
    ⟨⟨s.a.n,s.a.rows.tail⟩,s.acc++serial [decorate (s.a.rows.headD [])]⟩

private theorem len (a b : List Bool) : (pair a b).length=2*a.length+1+b.length :=
  pair_length a b

private theorem cons_ {n : Nat} (x : List (Finset (Fin n))) (xs : List (List (Finset (Fin n)))) :
    rowFrames (x::xs)=pair (records x) (rowFrames xs) := by
  simp [rowFrames,serial,NativeSupportNormalize.pair_cat]

private theorem empty_ {n : Nat} (xs : List (List (Finset (Fin n)))) :
    (rowFrames xs).length=0 ↔ xs=[] := by
  cases xs with
  | nil => simp [rowFrames,serial]
  | cons x xs => simp [cons_,len]

theorem query_step : Computes (fun s : State=>false::s.file)
    (fun s=>s.a.rows.isEmpty::s.advance.file) := by
  let src := fun s : State=>false::s.file
  have p : Prints src State.file := dropOne (fun _=>false) State.file
  let n := p.first.first
  let rows := p.first.second
  let acc := p.second
  have stop : Prints src (fun s=>[s.a.rows.isEmpty]) := by
    apply (rows.ifEmpty (constant src [true]) (constant src [false])).congr
    intro s
    change (if (rowFrames s.a.rows).length=0 then [true] else [false])=[s.a.rows.isEmpty]
    simp only [empty_]
    cases s.a.rows <;> rfl
  have split_ : Prints src (fun s=>pair (records s.row.ts) (rowFrames s.a.rows.tail)) := by
    apply (rows.ifEmpty (constant src (pair [] [])) rows).congr
    intro s
    cases h:s.a.rows with
    | nil => simp [h,State.row,rowFrames,records,serial]
    | cons x xs =>
      have no : (rowFrames (x::xs)).length≠0 := fun n=>List.cons_ne_nil _ _ ((empty_ _).mp n)
      change (if (rowFrames (x::xs)).length=0 then _ else rowFrames (x::xs))=_
      rw [if_neg no]
      simp [State.row,h,cons_]
  have bit := (n.both split_.first).computes.then_ (computes_scope.reindex State.row)
  have stamp : Computes src (fun s=>serial [decorate s.row.ts]) := by
    apply ((bit.both split_.first.computes).both (constant src []).computes).congr
    intro s
    simp only [serial,List.flatMap_singleton]
    rfl
  have go := (n.both split_.second).computes.both (acc.computes.append stamp)
  apply (stop.computes.append (SharpUpper.Canonical.Loop.Computes.selectEmpty
    rows.computes p.computes go)).congr
  intro s
  cases h:s.a.rows with
  | nil => rw [if_pos ((empty_ _).mpr rfl),State.advance,if_pos (by simp [h]),List.singleton_append]
  | cons x xs =>
    have no : (rowFrames (x::xs)).length≠0 := fun n=>List.cons_ne_nil _ _ ((empty_ _).mp n)
    rw [if_neg no,State.advance,if_neg (by simp [h])]
    simp only [State.file,Query.input,State.row,h,List.singleton_append]

def Query.stage (a : Query) (j : Nat) : State :=
  ⟨⟨a.n,a.rows.drop j⟩,serial ((a.rows.take j).map decorate)⟩

private theorem advances_ (a : Query) (j : Nat) : (a.stage j).advance=a.stage (j+1) := by
  by_cases h:j<a.rows.length
  · have e := List.drop_eq_getElem_cons h
    have he : (a.stage j).a.rows.isEmpty=false := by
      change (a.rows.drop j).isEmpty=false
      rw [e];rfl
    rw [State.advance,if_neg (by simp [he])]
    change State.mk ⟨a.n,(a.rows.drop j).tail⟩
      (serial ((a.rows.take j).map decorate) ++ serial [decorate ((a.rows.drop j).headD [])])=_
    rw [e]
    unfold Query.stage
    rw [List.take_succ_eq_append_getElem h,List.map_append]
    simp only [serial,List.flatMap_append,List.map_singleton]
    rfl
  · have le : a.rows.length≤j := Nat.le_of_not_gt h
    have he : (a.stage j).a.rows.isEmpty=true := by
      change (a.rows.drop j).isEmpty=true
      rw [List.drop_eq_nil_iff.mpr le];rfl
    rw [State.advance,if_pos he]
    simp [Query.stage,List.drop_eq_nil_iff.mpr le,List.drop_eq_nil_iff.mpr (Nat.le_succ_of_le le),
      List.take_of_length_le le,List.take_of_length_le (Nat.le_succ_of_le le)]

private theorem count_le {n : Nat} (rows : List (List (Finset (Fin n)))) :
    rows.length≤(rowFrames rows).length := by
  induction rows with
  | nil => simp [rowFrames,serial]
  | cons r rs ih => rw [cons_,len,List.length_cons];omega

private theorem tail_le {n : Nat} (rows : List (List (Finset (Fin n)))) (j : Nat) :
    (rowFrames (rows.drop j)).length≤(rowFrames rows).length := by
  induction rows generalizing j with
  | nil => simp
  | cons r rs ih =>
    cases j with
    | zero => exact le_rfl
    | succ j =>
      rw [List.drop_succ_cons,cons_,len]
      exact (ih j).trans (Nat.le_add_left ..)

private theorem payload_le {n : Nat} (rows : List (List (Finset (Fin n))))
    (r : List (Finset (Fin n))) (mem : r∈rows) :
    (records r).length≤(rowFrames rows).length := by
  induction rows with
  | nil => simp at mem
  | cons x xs ih =>
    rw [cons_,len]
    rcases List.mem_cons.mp mem with e|yes
    · subst x;omega
    · have q := ih yes;omega

private theorem cap_ (a : Query) (j : Nat) :
    (a.stage j).file.length≤(a.stage 0).file.length +
      (a.stage 0).file.length*(6*(a.stage 0).file.length+3) := by
  let s := (a.stage 0).file.length
  have n : a.n≤s := by simp [s,Query.stage,State.file,Query.input,len,tally];omega
  have body : (rowFrames a.rows).length≤s := by simp [s,Query.stage,State.file,Query.input,len,tally];omega
  have terms : a.rows.length≤s := (count_le _).trans body
  have ret : ∀ w∈(a.rows.take j).map decorate,w.length≤3*s+1 := by
    intro w hw
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hw
    have z := (payload_le _ _ (List.mem_of_mem_take mem)).trans body
    simp only [decorate,len,mask,List.length_ofFn]
    omega
  have h := serial_bound _ _ ret
  rw [List.length_map] at h
  have t : (a.rows.take j).length≤s := (by simp : (a.rows.take j).length≤a.rows.length).trans terms
  have ok := h.trans (Nat.mul_le_mul_right _ t)
  have r := tail_le a.rows j
  change (a.stage j).file.length≤s+s*(6*s+3)
  simp only [Query.stage,State.file,Query.input,len,tally,List.length_replicate]
  have m : s=4*a.n+3+2*(rowFrames a.rows).length := by
    simp [s,Query.stage,State.file,Query.input,len,tally,rowFrames,serial]
    omega
  have e : s*(2*(3*s+1)+1)=s*(6*s+3) := by congr 1;omega
  rw [e] at ok
  omega

theorem computes_query_incidence : Computes Query.input Query.out := by
  let N := fun a : Query=>a.rows.length+1
  let xs := fun (a : Query) j=>(a.stage j).file
  have tr : Computes (fun p : Σ a,Fin (N a)=>false::xs p.1 p.2.val)
      (fun p=>decide (p.2.val+1=N p.1)::xs p.1 (p.2.val+1)) := by
    apply (query_step.reindex (fun p : Σ a,Fin (N a)=>p.1.stage p.2.val)).congr
    intro ⟨a,j⟩
    change (a.stage j.val).a.rows.isEmpty::(a.stage j.val).advance.file=_
    rw [advances_]
    congr 1
    rw [Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq]
    change a.rows.drop j.val=[] ↔ j.val+1=N a
    rw [List.drop_eq_nil_iff]
    have h:=j.isLt
    dsimp [N] at *
    omega
  obtain ⟨B,e,poly⟩ : PolyBound (fun s=>s+1+s*(6*s+3)) := by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul
  have go := computes_trajectory N xs (fun _=>Nat.zero_lt_succ _) (B:=B) (e:=e)
    (by
      intro a
      have g:=count_le a.rows
      have h:=poly (xs a 0).length
      dsimp only at h
      simp only [N,xs,Query.stage,State.file,Query.input,len,List.drop_zero] at *
      omega) (by
      intro a j _
      have h := cap_ a j
      exact h.trans ((Nat.add_le_add_right (Nat.le_succ _) _).trans (poly (a.stage 0).file.length))) tr
  let p := copy Query.input
  have entry : Prints Query.input (fun a=>xs a 0) := (p.both (constant Query.input [])).congr
    (by intro a;rfl)
  let q := copy (fun a=>xs a (N a))
  have end_ : Prints (fun a=>xs a (N a)) Query.out := by
    apply (q.first.first.both q.second).congr
    intro a
    simp [N,Query.stage,Query.out,List.take_of_length_le (Nat.le_succ _)]
  exact (entry.computes.then_ go).then_ end_.computes

#print axioms query_step
#print axioms computes_query_incidence
end SharpETH.Compact.NativeIncidenceEnvelope


