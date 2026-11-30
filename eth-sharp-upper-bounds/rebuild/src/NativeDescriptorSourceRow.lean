import NativeIncidenceRowCount

namespace SharpETH.Compact.NativeDescriptorSourceRow
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeIncidenceEnvelope
open NativeSupportNormalize (records pair_cat)
open SharpUpper.Canonical (serial pair_length)
open SharpUpper.Canonical.Loop (computes_trajectory)

structure Job where
  q : Query
  i : Fin q.rows.length

def Job.file (a : Job) := pair (tally a.i.val) a.q.input
def Job.out (a : Job) := (Row.mk a.q.n (a.q.rows.get a.i)).file

def byteRow {n : Nat} (rows : List (List (Finset (Fin n)))) :=
  pair (records (rows.headD [])) (rowFrames rows.tail)

theorem byteRow_exact {n : Nat} (rows : List (List (Finset (Fin n)))) :
    byteRow rows=if rows=[] then pair [] [] else rowFrames rows := by
  cases rows <;> simp [byteRow,rowFrames,records,serial,pair_cat]

private theorem plen (x y : List Bool) : (pair x y).length=2*x.length+1+y.length :=
  pair_length x y

theorem frame_drop_le {n : Nat} (rows : List (List (Finset (Fin n)))) (j : Nat) :
    (rowFrames (rows.drop j)).length≤(rowFrames rows).length := by
  induction rows generalizing j with
  | nil => simp
  | cons a rs ih =>
    cases j with
    | zero => simp
    | succ j =>
      change (rowFrames (rs.drop j)).length≤(rowFrames (a::rs)).length
      have s := ih j
      have e := byteRow_exact (a::rs)
      simp only [List.cons_ne_nil,if_false,byteRow,List.headD_cons,List.tail_cons] at e
      rw [← e,plen]
      omega

def Job.state (a : Job) (j : Nat) :=
  pair (tally a.q.n) (pair (tally (a.i.val-j)) (rowFrames (a.q.rows.drop (min j a.i.val))))

theorem tick : Computes
    (fun x : Σ a : Job, Fin (a.i.val+1)=>false::x.1.state x.2.val)
    (fun x=>decide (x.2.val+1=x.1.i.val+1)::x.1.state (x.2.val+1)) := by
  let src := fun x : Σ a : Job,Fin (a.i.val+1)=>false::x.1.state x.2.val
  let v := fun x : Σ a : Job,Fin (a.i.val+1)=>tally (x.1.i.val-x.2.val)
  let rs := fun x : Σ a : Job,Fin (a.i.val+1)=>x.1.q.rows.drop (min x.2.val x.1.i.val)
  let r : Prints src (fun x=>x.1.state x.2.val) := dropOne (fun _=>false) _
  have rem : Prints src v := r.second.first
  have tail_ : Prints src (fun x=>rowFrames (rs x).tail) := by
    have frames : Prints src (fun x=>byteRow (rs x)) := by
      apply r.second.second.congr
      intro x
      have h : (rs x)≠[] := by
        intro h
        have e : (rs x).length=0 := by rw [h];rfl
        rw [show (rs x).length=x.1.q.rows.length-min x.2.val x.1.i.val from List.length_drop] at e
        have b := x.1.i.isLt
        omega
      rw [byteRow_exact,if_neg h]
    exact frames.second
  have prev : Prints src (fun x=>tally ((x.1.i.val-x.2.val)-1)) := by
    apply ((rem.both (constant src [true])).then_ (difference v (fun _=>[true]))).congr
    intro x
    simp [v,tally]
  let live := (r.first.both (prev.both tail_))
  have halt : Prints src (fun x=>[decide (x.2.val+1=x.1.i.val+1)]) := by
    apply (rem.ifEmpty (constant src [true]) (constant src [false])).congr
    intro x
    have h0:=x.2.isLt
    by_cases h:x.2.val=x.1.i.val
    · simp [v,h,tally]
    · have h' : 0<x.1.i.val-x.2.val := by omega
      simp [v,h,tally,Nat.ne_of_gt h']
  have selected := SharpUpper.Canonical.Loop.Computes.selectEmpty rem.computes r.computes live.computes
  apply (halt.computes.append selected).congr
  intro x
  have le : x.2.val≤x.1.i.val := Nat.le_of_lt_succ x.2.isLt
  by_cases eq : x.2.val=x.1.i.val
  · have star : x.1.state x.2.val=x.1.state (x.2.val+1) := by
      simp [Job.state,eq]
    simp [v,eq,tally]
    simpa only [eq] using star
  · have pos : x.1.i.val-x.2.val≠0 := by omega
    have a : min x.2.val x.1.i.val=x.2.val := min_eq_left le
    have b : min (x.2.val+1) x.1.i.val=x.2.val+1 := min_eq_left (by omega)
    have c : x.1.i.val-x.2.val-1=x.1.i.val-(x.2.val+1) := by omega
    simp [v,pos,tally,Job.state,rs,a,b,c,List.tail_drop]

theorem head_after_drop {α : Type} (xs : List α) (i : Fin xs.length) (d : α) :
    (xs.drop i.val).headD d=xs.get i := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    obtain ⟨i,hi⟩:=i
    cases i with
    | zero => rfl
    | succ i =>
      have h : i<xs.length := by simpa using hi
      exact ih ⟨i,h⟩

theorem measured_row_at : Computes Job.file Job.out := by
  let N := fun a : Job=>a.i.val+1
  have loop := computes_trajectory N Job.state (fun _=>Nat.zero_lt_succ _) (B:=3) (e:=1) (by
    intro a
    simp only [N,Job.state,plen,List.drop_zero,Nat.zero_min,Nat.sub_zero,tally,
      List.length_replicate,pow_one]
    omega) (by
    intro a j _
    have h := frame_drop_le a.q.rows (min j a.i.val)
    have z : a.i.val-j≤a.i.val := Nat.sub_le ..
    simp only [Job.state,plen,List.drop_zero,Nat.zero_min,Nat.sub_zero,tally,
      List.length_replicate,pow_one]
    omega) tick
  let p := copy Job.file
  have entry : Prints Job.file (fun a=>a.state 0) := by
    apply (p.second.first.both (p.first.both p.second.second)).congr
    intro a
    simp [Job.state]
  let s := fun a : Job=>a.state (N a)
  let o := copy s
  let tailRows := fun a : Job=>a.q.rows.drop a.i.val
  have nonempty (a : Job) : tailRows a≠[] := by
    unfold tailRows
    exact fun h=>Nat.not_le_of_gt a.i.isLt ((List.drop_eq_nil_iff).mp h)
  have frames : Prints s (fun a=>byteRow (tailRows a)) := by
    apply o.second.second.congr
    intro a
    rw [byteRow_exact,if_neg (nonempty a)]
    change rowFrames (a.q.rows.drop (min (a.i.val+1) a.i.val))=_
    rw [min_eq_right (Nat.le_succ _)]
  have final_ : Prints s Job.out := by
    apply (o.first.both frames.first).congr
    intro a
    change pair (tally a.q.n) (records ((tailRows a).headD [])) =
      pair (tally a.q.n) (records (a.q.rows.get a.i))
    rw [head_after_drop a.q.rows a.i []]
  exact (entry.computes.then_ loop).then_ final_.computes

#print axioms measured_row_at
#print axioms frame_drop_le
#print axioms tick

end SharpETH.Compact.NativeDescriptorSourceRow


