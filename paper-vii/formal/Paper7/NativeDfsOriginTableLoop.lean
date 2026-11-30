import Paper7.NativeDfsOriginTableStep
import Paper7.NativeDfsMeasuredIteration

/-! A fixed ordinary machine consumes the finite, already written row
stream. It preserves every nominal child word and uses the same full
accumulator for each real row. -/
noncomputable section
namespace Paper7.NativeDfsOrigin.Table
open NativeBinary FinitePrecision PermissionCoordinateInput NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages

theorem fold_next {q:Parent} (rs:List (Entry q)) (z:ℕ→FinitePrecision.Word (q.B+q.p)) (j:ℕ) (hj:j<rs.length):
    fold (rs.take (j+1)) z=accumulate (fold (rs.take j) z) rs[j]:=by
  rw [List.take_succ_eq_append_getElem hj,fold,List.foldl_append]
  rfl

theorem positive:∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,
    ∀(q:Parent) (rs:List (Entry q)) (z:ℕ→FinitePrecision.Word (q.B+q.p)),0<rs.length→
    let P:=C*((state rs z).length+1)^e
    ∃u≤P,FileCall.Returns Z o (Fields.word (state rs z))
      (Fields.word (words (q.B+q.p) q.C (fold rs z))) u P:=by
  obtain ⟨D,d,A,a,step_⟩:=LineStep.ordinary.returns
  obtain ⟨Z,o,B,b,loop⟩:=Exchange.Controller.bounded D d
  have fee:PolyBound (fun n=>B*(n+1)^b+n*(116*(n+1)+28*(A*(n+2)^a))+16*(A*(n+2)^a)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pay⟩:=fee
  refine ⟨Z,o,C,e,?_⟩
  intro q rs z pos
  let N:=rs.length
  let L:=(state rs z).length
  let T:=A*(L+2)^a
  let acc:=fun j=>fold (rs.take j) z
  let fs:=fun j=>if j=N then words (q.B+q.p) q.C (acc j) else state (rs.drop j) (acc j)
  have sizes (j:ℕ) (_hj:j≤N):(fs j).length≤L:=by
    have short:=record_drop rs j
    dsimp only [fs]
    split
    · rw [bytes]
      unfold L
      rw [state_size]
      omega
    · rw [state_size]
      unfold L
      rw [state_size]
      omega
  have calls (j:ℕ) (hj:j<N):∃u≤T,FileCall.Returns D d (Fields.word (false::fs j))
      (Fields.word (decide (j+1=N)::fs (j+1))) u T:=by
    let v:LineStep:=⟨q,rs[j],rs.drop (j+1),acc j⟩
    have old:v.source=false::fs j:=by
      simp only [LineStep.source,fs,if_neg (Nat.ne_of_lt hj)]
      exact congrArg (fun tail=>false::state tail (acc j)) (List.drop_eq_getElem_cons hj).symm
    have next_:acc (j+1)=accumulate (acc j) rs[j]:=fold_next rs z j hj
    have done_:v.result=decide (j+1=N)::fs (j+1):=by
      change (if (rs.drop (j+1)).length=0 then true::v.answer else false::state (rs.drop (j+1)) (accumulate (acc j) rs[j]))=_
      rw [List.length_drop]
      by_cases last:j+1=N
      · rw [if_pos (by omega),show decide (j+1=N)=true from decide_eq_true last]
        simp only [fs,if_pos last]
        rw [next_]
        rfl
      · rw [if_neg (by omega),show decide (j+1=N)=false from decide_eq_false last]
        simp only [fs,if_neg last]
        rw [next_]
    obtain ⟨u,hu,run_⟩:=step_ v
    have bound:v.source.length+1≤L+2:=by rw [old,List.length_cons];have h:=sizes j hj.le;omega
    have cap:u≤T:=hu.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left bound a))
    rw [old,done_] at run_
    exact ⟨u,cap,space_mono run_ cap⟩
  obtain ⟨u,hu,run_⟩:=loop N fs L T T pos sizes calls
  have first_:fs 0=state rs z:=by
    have neq:(0:ℕ)≠N:=Nat.ne_of_lt pos
    simp only [fs,if_neg neq,acc,List.take_zero,List.drop_zero,fold,List.foldl_nil]
  have last_:fs N=words (q.B+q.p) q.C (fold rs z):=by simp [fs,acc,N]
  rw [first_,last_] at run_
  have num:N≤L:=by have bound:=record_count rs;unfold L;rw [state_size];unfold N;omega
  have time_:u≤B*(L+1)^b+L*(116*(L+1)+28*T):=
    hu.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ num) _)
  have total:B*(L+1)^b+L*(116*(L+1)+28*T)+16*T≤C*(L+1)^e:=pay L
  refine ⟨u,by change u≤C*(L+1)^e;omega,space_mono run_ ?_⟩
  change B*(L+1)^b+16*T≤C*(L+1)^e
  omega

end Paper7.NativeDfsOrigin.Table
#print axioms Paper7.NativeDfsOrigin.Table.positive
