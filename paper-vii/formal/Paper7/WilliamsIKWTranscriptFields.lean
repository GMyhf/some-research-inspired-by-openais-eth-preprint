import Paper7.WilliamsIKWTranscriptBytes
import Paper7.WilliamsIKWFieldTape

/-! Slice fixed-width challenge words on ordinary tapes. A fresh field is
written at the end of the physical prefix and an addressed field is
decoded with a unary bound of twice the public alphabet size. -/
noncomputable section
namespace Paper7.WilliamsIKW.Transcript
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitEncoding ReductionLanguages MainUniform MainUniform.Numbers

def bytes (Q:ℕ) (v:List (Fin Q)):Word:=v.flatMap (fun a=>Code.field (bits Q) a.val)

theorem row_bytes (Q:ℕ) (v:Fin k→Fin Q):
    bytes Q (List.ofFn v)=(List.ofFn (fun j=>Code.field (bits Q) (v j).val)).flatten:=by
  simp only [bytes,List.flatMap_def,List.map_ofFn,Function.comp_def]

theorem prior_bytes {S:Shape} {n Q:ℕ} (i:Fin (S.rounds.at_ n)) (r:Challenges S n Q):
    prior i r=bytes Q ((List.ofFn r).take i.val):=by
  have cut:List.ofFn (fun j:Fin i.val=>r ⟨j.val,j.isLt.trans i.isLt⟩)=(List.ofFn r).take i.val:=by
    apply List.ext_getElem (by simp)
    intro a ha hb
    simp
  rw [←cut,row_bytes];rfl

theorem history_bytes {S:Shape} {n Q:ℕ} (i:Fin (S.rounds.at_ n)) (r:Challenges S n Q) (z:Fin Q):
    history i r z=bytes Q (List.ofFn (value i r z)):=by
  rw [row_bytes,List.ofFn_succ_last,List.flatten_append]
  simp [history,prior,value]

theorem take_bytes (Q:ℕ) (v:List (Fin Q)) (j:ℕ):
    (bytes Q v).take (j*bits Q)=bytes Q (v.take j):=by
  induction v generalizing j with
  | nil=>simp [bytes]
  | cons a u ih=>
    cases j with
    | zero=>simp [bytes]
    | succ j=>
      have eq_: (j+1)*bits Q=(Code.field (bits Q) a.val).length+j*bits Q:=by rw [Code.field_length];ring
      simp only [eq_,List.take_succ_cons,bytes,List.flatMap_cons,List.take_length_add_append]
      exact congrArg (List.append _) (ih j)

theorem drop_bytes (Q:ℕ) (v:List (Fin Q)) (j:ℕ):
    (bytes Q v).drop (j*bits Q)=bytes Q (v.drop j):=by
  induction v generalizing j with
  | nil=>simp [bytes]
  | cons a u ih=>
    cases j with
    | zero=>simp [bytes]
    | succ j=>
      have eq_: (j+1)*bits Q=(Code.field (bits Q) a.val).length+j*bits Q:=by rw [Code.field_length];ring
      simpa only [eq_,List.drop_succ_cons,bytes,List.flatMap_cons,List.drop_length_add_append] using ih j

theorem cell_bytes (Q:ℕ) (v:Fin k→Fin Q) (j:Fin k):
    ((bytes Q (List.ofFn v)).drop (j.val*bits Q)).take (bits Q)=Code.field (bits Q) (v j).val:=by
  have h:j.val < (List.ofFn v).length:=List.length_ofFn ▸ j.isLt
  rw [drop_bytes,List.drop_eq_getElem_cons h]
  simp only [bytes,List.flatMap_cons,List.getElem_ofFn]
  exact List.take_left' (Code.field_length ..)

theorem prior_take {S:Shape} {n Q:ℕ} (i:Fin (S.rounds.at_ n)) (r:Challenges S n Q):
    (challengeFile r).take (i.val*bits Q)=prior i r:=by
  rw [prior_bytes,←take_bytes,row_bytes];rfl

theorem written {α:Type} {s:α→Word} {S:Shape} {n Q:α→ℕ} (i:(x:α)→Fin (S.rounds.at_ (n x)))
    (r:(x:α)→Challenges S (n x) (Q x)) (z:(x:α)→Fin (Q x))
    (pos:∀x,0<Q x) (q:N s Q) (idx:N s (fun x=>(i x).val)) (val:N s (fun x=>(z x).val))
    (all_:Computes s (fun x=>challengeFile (r x))):Computes s (fun x=>List.ofFn (query (i x) (r x) (z x))):=by
  have width:=FieldTape.binary_width pos q
  have pre:Computes s (fun x=>prior (i x) (r x)):=
    (WilliamsLex.split_file (mul idx width) all_).first.congr (fun x=>prior_take (i x) (r x))
  have last_:=WilliamsTableau.Fields.unary (fun x=>(z x).isLt.trans_le (Nat.lt_log2_self (n:=Q x)).le) width val
  exact (pre.append last_).congr (fun x=>(query_bytes (i x) (r x) (z x)).symm)

theorem read_binary {α:Type} {s:α→Word} {Q:α→ℕ} (v:(x:α)→Fin (bits (Q x))→Bool)
    (pos:∀x,0<Q x) (q:N s Q) (word_:Computes s (fun x=>List.ofFn (v x))):
    N s (fun x=>FiniteThreshold.number (v x)):=by
  have width:=FieldTape.binary_width pos q
  have bound (x:α):2^bits (Q x)≤2*(Q x):=by
    unfold bits;rw [pow_succ,Nat.log2_eq_log_two,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.ne_of_gt (pos x)))
  have cap:=TupleWords.Grid.power s (fun _=>2) (bits∘Q) (fun x=>2*Q x) (fun _=>Nat.zero_lt_two)
    bound (const s 2) width (mul (const s 2) q)
  exact WilliamsLex.numeric _ v width cap word_

theorem read_row {α:Type} {s:α→Word} {Q k:α→ℕ} (v:(x:α)→Fin (k x)→Fin (Q x))
    (j:(x:α)→Fin (k x)) (pos:∀x,0<Q x) (q:N s Q) (idx:N s (fun x=>(j x).val))
    (all_:Computes s (fun x=>bytes (Q x) (List.ofFn (v x)))):N s (fun x=>(v x (j x)).val):=by
  have width:=FieldTape.binary_width pos q
  have dropped:=(WilliamsLex.split_file (mul idx width) all_).second
  have fld:=((WilliamsLex.split_file width dropped).first).congr (fun x=>cell_bytes (Q x) (v x) (j x))
  have numeric:=read_binary (fun x=>FiniteThreshold.digits (bits (Q x)) (v x (j x)).val) pos q fld
  exact numeric.congr (fun x=>congrArg tally
    (FiniteThreshold.number_digits _ _ ((v x (j x)).isLt.trans_le (Nat.lt_log2_self (n:=Q x)).le)))

theorem read_history {α:Type} {s:α→Word} {S:Shape} {n Q:α→ℕ} (i:(x:α)→Fin (S.rounds.at_ (n x)))
    (r:(x:α)→Challenges S (n x) (Q x)) (z:(x:α)→Fin (Q x)) (j:(x:α)→Fin ((i x).val+1))
    (pos:∀x,0<Q x) (q:N s Q) (idx:N s (fun x=>(j x).val))
    (w:Computes s (fun x=>history (i x) (r x) (z x))):N s (fun x=>(value (i x) (r x) (z x) (j x)).val):=
  read_row (fun x=>value (i x) (r x) (z x)) j pos q idx
    (w.congr (fun x=>history_bytes (i x) (r x) (z x)))

end Paper7.WilliamsIKW.Transcript
#print axioms Paper7.WilliamsIKW.Transcript.written
#print axioms Paper7.WilliamsIKW.Transcript.read_binary
#print axioms Paper7.WilliamsIKW.Transcript.read_history
