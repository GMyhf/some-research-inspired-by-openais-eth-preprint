import NativeIncidenceQuery

namespace SharpETH.Compact.NativeIncidenceEnvelope
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeSupportNormalize (records)
open SharpUpper.Canonical (serial pair_length)
open SharpUpper.Canonical.Loop (computes_trajectory)

structure Cursor where
  a : Query
  done_ : Nat

def Cursor.file (s : Cursor) := pair (tally s.done_) (rowFrames s.a.rows)

def Cursor.advance (s : Cursor) : Cursor :=
  if s.a.rows.isEmpty then s else ⟨⟨s.a.n,s.a.rows.tail⟩,s.done_+1⟩

private theorem frame_len (x y : List Bool) : (pair x y).length=2*x.length+1+y.length :=
  pair_length x y

private theorem row_cons {n : Nat} (r : List (Finset (Fin n))) (rs : List (List (Finset (Fin n)))) :
    rowFrames (r::rs)=pair (records r) (rowFrames rs) := by
  simp [rowFrames,serial,NativeSupportNormalize.pair_cat]

private theorem empty_size {n : Nat} (rs : List (List (Finset (Fin n)))) :
    (rowFrames rs).length=0 ↔ rs=[] := by
  cases rs with
  | nil => simp [rowFrames,serial]
  | cons r rs => simp [row_cons,frame_len]

theorem count_step : Prints (fun s : Cursor=>false::s.file)
    (fun s=>s.a.rows.isEmpty::s.advance.file) := by
  let src := fun s : Cursor=>false::s.file
  have raw : Prints src Cursor.file := dropOne (fun _=>false) Cursor.file
  let acc := raw.first
  let rows := raw.second
  have stop : Prints src (fun s=>[s.a.rows.isEmpty]) := by
    apply (rows.ifEmpty (constant src [true]) (constant src [false])).congr
    intro s
    change (if (rowFrames s.a.rows).length=0 then [true] else [false])=[s.a.rows.isEmpty]
    simp only [empty_size]
    cases s.a.rows <;> rfl
  have tails : Prints src (fun s=>rowFrames s.a.rows.tail) := by
    have s2 : Prints src (fun s=>pair (records (s.a.rows.headD [])) (rowFrames s.a.rows.tail)) := by
      apply (rows.ifEmpty (constant src (pair [] [])) rows).congr
      intro s
      cases h:s.a.rows with
      | nil => simp [rowFrames,records,serial]
      | cons r rs =>
        have ne : (rowFrames (r::rs)).length≠0 := fun e=>List.cons_ne_nil _ _ ((empty_size _).mp e)
        change (if (rowFrames (r::rs)).length=0 then _ else rowFrames (r::rs))=_
        rw [if_neg ne]
        simp [row_cons]
    exact s2.second
  have next := acc.successor.both tails
  have finish : Prints src (fun s=>s.advance.file) := by
    apply (Paper7.NativeDfsLeaf.MaskFile.choose stop raw next).congr
    intro s
    by_cases h : s.a.rows.isEmpty=true
    · have eq : s.advance=s := if_pos h
      rw [eq]
      simp [h]
    · have eq : s.advance=Cursor.mk ⟨s.a.n,s.a.rows.tail⟩ (s.done_+1) := if_neg h
      rw [eq]
      simp [h,Cursor.file]
  exact stop.append finish

def Query.counter (a : Query) (j : Nat) : Cursor :=
  ⟨⟨a.n,a.rows.drop j⟩,min j a.rows.length⟩

private theorem changes (a : Query) (j : Nat) :
    (a.counter j).advance=a.counter (j+1) := by
  by_cases h:j<a.rows.length
  · have e := List.drop_eq_getElem_cons h
    have ready : (a.counter j).a.rows.isEmpty=false := by change (a.rows.drop j).isEmpty=false;rw [e];rfl
    rw [Cursor.advance,if_neg (by simp [ready])]
    change Cursor.mk ⟨a.n,(a.rows.drop j).tail⟩ (min j a.rows.length+1) = _
    rw [e]
    simp [Query.counter,min_eq_left (Nat.le_of_lt h),min_eq_left (Nat.succ_le_iff.mpr h)]
  · have h₀ : a.rows.length≤j := Nat.le_of_not_gt h
    have h₁ : a.rows.length≤j+1 := Nat.le_succ_of_le h₀
    have ready : (a.counter j).a.rows.isEmpty=true := by
      change (a.rows.drop j).isEmpty=true
      rw [List.drop_eq_nil_iff.mpr h₀];rfl
    rw [Cursor.advance,if_pos ready]
    simp [Query.counter,List.drop_eq_nil_iff.mpr h₀,List.drop_eq_nil_iff.mpr h₁,min_eq_right h₀,min_eq_right h₁]

private theorem rows_bound {n : Nat} (xs : List (List (Finset (Fin n)))) :
    xs.length≤(rowFrames xs).length := by
  induction xs with
  | nil => simp [rowFrames,serial]
  | cons r rs ih => rw [row_cons,frame_len,List.length_cons];omega

private theorem tails_bound {n : Nat} (xs : List (List (Finset (Fin n)))) (j : Nat) :
    (rowFrames (xs.drop j)).length≤(rowFrames xs).length := by
  induction xs generalizing j with
  | nil => simp
  | cons r rs ih =>
    cases j with
    | zero => exact le_rfl
    | succ j =>
      rw [List.drop_succ_cons,row_cons,frame_len]
      exact (ih j).trans (Nat.le_add_left ..)

theorem computes_row_tally : Computes Query.input (fun a=>tally a.rows.length) := by
  let N := fun a : Query=>a.rows.length+1
  let tr := fun (a : Query) j=>(a.counter j).file
  have raw_step :
      Computes (fun p : Σ a,Fin (N a)=>false::tr p.1 p.2.val)
        (fun p=>decide (p.2.val+1=N p.1)::tr p.1 (p.2.val+1)) := by
    apply (count_step.reindex (fun p : Σ a,Fin (N a)=>p.1.counter p.2.val)).computes.congr
    intro ⟨a,j⟩
    change (a.counter j.val).a.rows.isEmpty::(a.counter j.val).advance.file=_
    rw [changes]
    congr 1
    rw [Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq]
    change a.rows.drop j.val=[] ↔ j.val+1=N a
    rw [List.drop_eq_nil_iff]
    have c:=j.isLt
    dsimp [N] at *
    omega
  have loop := computes_trajectory N tr (fun _=>Nat.zero_lt_succ _) (B:=3) (e:=1)
    (by
      intro a
      have cap:=rows_bound a.rows
      simp only [N,tr,Query.counter,Cursor.file,frame_len,List.drop_zero,Nat.zero_min,
        tally,List.length_replicate,pow_one]
      omega) (by
      intro a j _
      have cap:=rows_bound a.rows
      have t:=tails_bound a.rows j
      have m:=min_le_right j a.rows.length
      simp only [tr,Query.counter,Cursor.file,frame_len,List.drop_zero,Nat.zero_min,
        tally,List.length_replicate,pow_one]
      omega) raw_step
  let p := copy Query.input
  have entry : Prints Query.input (fun a=>tr a 0) := by
    apply ((constant Query.input []).both p.second).congr
    intro a
    simp [tr,Query.counter,Cursor.file,tally]
  have out : Prints (fun a=>tr a (N a)) (fun a=>tally a.rows.length) := by
    apply ((copy (fun a=>tr a (N a))).first).congr
    intro a
    simp [N,Query.counter]
  exact (entry.computes.then_ loop).then_ out.computes

theorem annotated_rows : Computes Query.input (fun a=>pair (tally a.rows.length) a.input) :=
  computes_row_tally.both (copy Query.input).computes

#print axioms count_step
#print axioms computes_row_tally
#print axioms annotated_rows
end SharpETH.Compact.NativeIncidenceEnvelope



