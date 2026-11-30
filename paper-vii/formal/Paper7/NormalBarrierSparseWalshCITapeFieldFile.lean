import Paper7.NormalBarrierSparseWalshCITapeFieldTrace
import Paper7.NormalBarrierSparseWalshCITapeHeaderBody
import Paper7.NormalBarrierSparseWalshCITapeFoldInputTime

/-! One sequential complete field-splitting machine enumerates every
channel in order and every binary bin in that channel, charging only
linear external volume and short metadata/coordinate width. -/
namespace Paper7.NormalBarrier.SparseWalshCI.FieldScan
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem channels (tag:Word) (b ch cap:ℕ) (fs:List (List Word)) (width:∀r∈fs,∀x∈r,x.length=b+1) (room:ch+fs.length≤cap):
    RecordSegments.Runs spec (limit tag b cap) ⟨tag,b,ch,0,[]⟩ ⟨tag,b,ch+fs.length,0,[]⟩
      (signals fs) (Scratch.Map.records (data tag b ch fs)) := by
  induction fs generalizing ch with
  | nil=>exact RecordSegments.nil_ _ _ _ (head _ _ _ _ _ _ (by omega) (Nat.zero_le _)).1
  | cons r rs ih=>
    let n:=limit tag b cap
    have small:ch≤cap:=by omega
    have inc:ch+1≤cap:=by simp only [List.length_cons] at room;omega
    have first:=fields tag b ch cap 0 r (width r (by simp)) small
    have gap:=event (State.mk tag b ch (0+r.length) []) (State.mk tag b (ch+1) 0 []) none [] n rfl rfl
      (head _ _ _ _ _ _ small (Nat.zero_le _)).1 (head _ _ _ _ _ _ inc (Nat.zero_le _)).1 (Nat.zero_le _) (Nat.zero_le _)
    have rest:=ih (ch+1) (fun a h=>width a (List.mem_cons_of_mem _ h)) (by simp only [List.length_cons] at room;omega)
    have together:=RecordSegments.append first (RecordSegments.append gap rest)
    have i_:ch+1+rs.length=ch+(r::rs).length:=by simp;omega
    simpa only [signals,data,Scratch.Map.records,List.flatMap_cons,List.flatMap_append,List.append_assoc,
      List.singleton_append,List.nil_append,i_,n] using together

theorem tokens (fs:List (List Word)):
    (signals fs).map Option.toList=HeaderScan.tokens (fs.map List.flatten) := by
  induction fs with
  | nil=>rfl
  | cons r rs ih=>simp only [signals,HeaderScan.tokens,List.map_cons,List.flatMap_cons,List.map_append,List.map_map,
      Function.comp_def,Option.toList_none] at ih ⊢;rw [ih];rfl

theorem physical : ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀(tag:Word) (b:ℕ) (fs:List (List Word)),
    (∀r∈fs,∀x∈r,x.length=b+1)→
    let x:=RecordScan.file (code (init tag b)) (HeaderScan.tokens (fs.map List.flatten))
    let y:=Scratch.Map.records (data tag b 0 fs)
    ∃t≤(x.length+1)*(A*(limit tag b fs.length+1)^e),FileCall.Returns D o (Fields.word x) (Fields.word y) t t := by
  obtain ⟨D,o,A,e,exec⟩:=TapeFold.input_time spec local_
  refine ⟨D,o,A,e,?_⟩;intro tag b fs width
  obtain ⟨eq_,sizes⟩:=channels tag b 0 fs.length fs width (by omega)
  have r:=exec (limit tag b fs.length) (init tag b) (signals fs) sizes (Nat.zero_le _) (Nat.zero_le _)
  have raw:TapeFold.file spec (init tag b) (signals fs)=RecordScan.file (code (init tag b)) (HeaderScan.tokens (fs.map List.flatten)):=by
    change RecordScan.file _ ((signals fs).map Option.toList)=_;rw [tokens];rfl
  have out:TapeFold.result spec (init tag b) (signals fs)=Scratch.Map.records (data tag b 0 fs):=by
    unfold TapeFold.result
    change []++((TapeFold.process spec ⟨tag,b,0,0,[]⟩ (signals fs)).2++[]) = _
    rw [eq_,List.nil_append,List.append_nil]
  simpa only [raw,out] using r

end Paper7.NormalBarrier.SparseWalshCI.FieldScan
#print axioms Paper7.NormalBarrier.SparseWalshCI.FieldScan.physical

