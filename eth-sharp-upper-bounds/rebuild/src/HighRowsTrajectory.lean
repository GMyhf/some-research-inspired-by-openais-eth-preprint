import HighBranchRowsStep

namespace SharpETH.HighLaunch
open SharpETH.Compact
open Paper7 Paper7.NativeDfsControl.Files Paper7.ReductionLanguages
open NativeHighTerm (mask)
open NativeSupportNormalize (records)
open SharpUpper.Canonical (serial frame frame_length encodeList encodeList_length pair_length)
open SharpUpper.Canonical.Loop
set_option autoImplicit false
set_option warningAsError true

structure Prep where
  q : Query
  h : q.H → Bool

def Prep.stage (a : Prep) (i : ℕ) : RowsTick :=
  ⟨a.q,a.h,a.q.rows.drop i,(a.q.rows.take i).flatMap (a.q.oneFrame a.h)⟩

private theorem next_ (a : Prep) (i : ℕ) : (a.stage i).next = a.stage (i+1) := by
  by_cases h : i < a.q.rows.length
  · have e := List.drop_eq_getElem_cons h
    have occ : (a.stage i).todo.isEmpty=false := by
      change (a.q.rows.drop i).isEmpty=false
      rw [e]
      rfl
    rw [RowsTick.next,if_neg (by simp [occ])]
    unfold Prep.stage
    rw [e,List.take_succ_eq_append_getElem h,List.flatMap_append]
    simp [List.getElem?_eq_getElem h]
  · have le : a.q.rows.length ≤ i := by omega
    have z : (a.stage i).todo.isEmpty=true := by
      change (a.q.rows.drop i).isEmpty=true
      rw [List.drop_eq_nil_iff.mpr le]
      rfl
    rw [RowsTick.next,if_pos z]
    simp [Prep.stage,List.take_of_length_le le,List.drop_eq_nil_iff.mpr le,
      List.take_of_length_le (show a.q.rows.length ≤ i+1 by omega),
      List.drop_eq_nil_iff.mpr (show a.q.rows.length ≤ i+1 by omega)]

private theorem serial_clean (a : Prep) (rs : List a.q.Row) :
    rs.flatMap (a.q.oneFrame a.h) =
    serial ((((rs.map (a.q.row a.h)).filter (fun row=> !row.isEmpty)).map records)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,ih,List.map_cons]
    change (if (a.q.row a.h r).isEmpty then [] else pair (records (a.q.row a.h r)) []) ++ _ = _
    rw [List.filter_cons]
    cases em : (a.q.row a.h r).isEmpty
    · simp [serial]
      rfl
    · simp

private theorem byte_caps :
    ∃ B e : ℕ, ∀ a : Prep, (a.q.rows.length+1)≤B*((a.stage 0).file.length+1)^e ∧
      ∀ i,(a.stage i).file.length≤B*((a.stage 0).file.length+1)^e := by
  obtain ⟨A,d,sz⟩ := LiveDomain.computes_live_row.size_bound
  obtain ⟨B,e,hh⟩ : PolyBound (fun s=>s+1+s*(2*(A*(s+1)^d)+1)) := by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant |
      apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  refine ⟨B,e,?_⟩
  intro a
  let s := (a.stage 0).file.length
  have base : s=4*a.q.n+3+2*(encodeList a.q.encRow a.q.rows).length := by
    simp [s,Prep.stage,RowsTick.file,exact_pair_length,mask]
    omega
  have input_le : (encodeList a.q.encRow a.q.rows).length≤s := by omega
  have row_le : a.q.rows.length≤s := by
    have p := encodeList_length a.q.encRow a.q.rows
    omega
  have aux (j : ℕ) : (a.stage j).done_.length ≤ s*(2*(A*(s+1)^d)+1) := by
    let W := (a.q.rows.take j).map (a.q.oneFrame a.h)
    have len : (a.stage j).done_.length = (W.map List.length).sum := by
      simp [Prep.stage,W,List.length_flatMap,Function.comp_def]
    rw [len]
    have one : ∀ x ∈ W,(x : List Bool).length≤2*(A*(s+1)^d)+1 := by
      intro x hx
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
      have enc := frame_payload_le a.q.encRow a.q.rows r (List.mem_of_mem_take hr)
      have n : (a.q.job a.h r).src.length+1≤s+1 := by
        simp [NativeHighRow.Job.src,Query.job,exact_pair_length,mask,Query.encRow] at *
        omega
      have n' := Nat.mul_le_mul_left A (Nat.pow_le_pow_left n d)
      have v := (sz (a.q.job a.h r)).trans n'
      change (records (a.q.one a.h r)).length≤A*(s+1)^d at v
      unfold Query.oneFrame
      split
      · simp
      · simp only [exact_pair_length, List.length_nil]
        omega
    calc
      _ ≤ W.length*(2*(A*(s+1)^d)+1) := by
        have helper (l : List (List Bool)) (c : ℕ) (h : ∀ z∈l,z.length≤c) :
            (l.map List.length).sum≤l.length*c := by
          induction l with
          | nil => simp
          | cons x xs ih =>
            have head := h x List.mem_cons_self
            have tail := ih (fun z hz=>h z (List.mem_cons_of_mem _ hz))
            simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
            omega
        exact helper W _ one
      _ ≤ _ := Nat.mul_le_mul_right _ (by
        dsimp [W]
        rw [List.length_map,List.length_take]
        exact (Nat.min_le_right ..).trans row_le)
  have L (j : ℕ) : (a.stage j).file.length≤s+s*(2*(A*(s+1)^d)+1) := by
    have drop := encode_drop_le a.q.encRow a.q.rows j
    have paid := aux j
    simp [Prep.stage,RowsTick.file,exact_pair_length,mask] at *
    omega
  change a.q.rows.length+1≤B*(s+1)^e ∧ ∀ i,(a.stage i).file.length≤B*(s+1)^e
  have bound : s+1+s*(2*(A*(s+1)^d)+1)≤B*(s+1)^e := hh s
  exact ⟨by omega,fun j=>(L j).trans (by omega)⟩

def Prep.input (a : Prep) := a.q.raw a.h
def Prep.output (a : Prep) := a.q.request a.h

/-- A real polynomial-time file preparation from current physically
chosen T/F masks and original rows to this branch's mode-kernel request. -/
theorem actual_prepare : Computes Prep.input Prep.output := by
  let N := fun a : Prep=>a.q.rows.length+1
  let xs := fun (a : Prep) (j : ℕ)=>(a.stage j).file
  have st : Computes (fun p : Σ a, Fin (N a)=>false::xs p.1 p.2.val)
      (fun p=>decide (p.2.val+1=N p.1)::xs p.1 (p.2.val+1)) := by
    apply (rows_step.reindex (fun p : Σ a, Fin (N a)=>p.1.stage p.2.val)).congr
    intro ⟨a,j⟩
    change (a.stage j.val).todo.isEmpty::(a.stage j.val).next.file = _
    rw [next_]
    congr 1
    rw [Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq]
    change a.q.rows.drop j.val=[] ↔ j.val+1=N a
    rw [List.drop_eq_nil_iff]
    have h:=j.isLt
    dsimp [N] at *
    omega
  obtain ⟨B,e,caps⟩ := byte_caps
  have go := computes_trajectory N xs (fun _=>Nat.zero_lt_succ _) (B:=B) (e:=e)
    (fun a=>(caps a).1) (fun a j _=>(caps a).2 j) st
  let pre := copy Prep.input
  have start : Computes Prep.input (fun a=>xs a 0) :=
    (pre.first.both (pre.second.first.both (pre.second.second.both (constant _ [])))).computes
  let p := copy (fun a=>xs a (N a))
  have oldN : Prints (fun a=>xs a (N a)) (fun a=>tally a.q.n) :=
    p.first.length_.congr (fun a=>by simp [mask,Prep.stage])
  have emptyJob : Prints (fun a=>xs a (N a)) (fun a=>(a.q.job a.h []).src) :=
    p.first.both (p.second.first.both (constant _ [false]))
  have width := (emptyJob.computes.then_
    (LiveDomain.computes_live_packet.reindex (fun a : Prep=>a.q.job a.h []))).first
  have rows : Prints (fun a=>xs a (N a)) (fun a=>NativeIncidenceEnvelope.rowFrames (a.q.liveRows a.h)) := by
    apply p.second.second.second.congr
    intro a
    change (a.q.rows.take (N a)).flatMap (a.q.oneFrame a.h) = _
    rw [List.take_of_length_le (show a.q.rows.length≤N a by dsimp [N];omega),serial_clean]
    rfl
  have finish : Computes (fun a=>xs a (N a)) Prep.output :=
    oldN.computes.both (width.both rows.computes)
  exact (start.then_ go).then_ finish
#print axioms actual_prepare

end SharpETH.HighLaunch
