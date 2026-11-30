import Paper7.AlgebraPermissionGaussianPivotScan
import Paper7.NativeBinarySelectTemplate
import Paper7.NativeBinaryView

/-! The first nonzero pivot in a signed integer table becomes a true
one-hot RAM flag record. The singular column writes all zero flags.
Each flag is computed from its original signed table entry. -/
set_option maxHeartbeats 1600000
namespace Paper7.PermissionGaussianPivotTable
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianPivotPhase PermissionGaussianPivotBits PermissionGaussianRun PermissionGaussianMinors

def flags (w d n:ℕ):=prefix_ w d n+1
def flagT (w d n:Term k):=(prefT w d n).plus (.constant 1)
def gather (w d n:ℕ):List Row:=mapRows n (mark w d) (mark w d) (flags w d n) (fun x _=>x)
def emitGather (w d n:Term k):Family k:=let src:=markT w.up d.up (.var (Fin.last k))
  mapTemplate n src src (flagT w d n) (fun x _=>x)
def code_ (w d n:ℕ) (address:ℕ→ℕ):List Row:=PermissionGaussianPivotScan.code w d address n++gather w d n
def emit (w d n:Term k) (address:Term (k+1)):Family k:=
  .seq (PermissionGaussianPivotScan.emitter w d n address) (emitGather w d n)

theorem printed (w d n:Term k) (address:Term (k+1)) (v:Fin k→ℕ):(emit w d n address).rows v=
    code_ (w.eval v) (d.eval v) (n.eval v) (fun i=>address.eval (extend v i)):=by
  simp only [emit,Family.rows,PermissionGaussianPivotScan.printed,emitGather,map_template,prefT,markT,flagT,
    Term.plus,Term.times_value,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last,
    code_,gather,flags,prefix_]
  rfl

theorem collect (w d n:ℕ) (m:ℤ→Bool):
    let s:=rows 0 m (gather w d n)
    (∀i:ℕ,i<flags w d n → s i=m i) ∧
      ∀i:Fin n,s (flags w d n+i:ℕ)=m (mark w d i):=by
  refine ⟨fun i hi=>map_old _ _ _ _ _ _ i hi,?_⟩
  have source:∀i,i<n→mark w d i<flags w d n:=by intro i hi;unfold mark flags prefix_;omega
  have h:=map_value n (mark w d) (mark w d) (flags w d n) (fun x _=>x) m source source
  exact view_field _ _ _ _ h

theorem value (k d n:ℕ) (address:ℕ→ℕ) (A:ZSquare (n+1)) (m:ℤ→Bool)
    (fit:∀i:Fin (n+1),address i+(k+1)≤d)
    (bound:∀i:Fin (n+1),(A i 0).natAbs<2^k)
    (src:∀i:Fin (n+1),view m (address i) (k+1)=encode (k+1) (A i 0:Word (k+1))):
    let w:=k+1
    let s:=rows 0 m (code_ w d (n+1) address)
    (∀i:ℕ,i<d → s i=m i) ∧
      s (prefix_ w d (n+1))=(pivotRow A).isSome ∧
      ∀r:Fin (n+1),s (flags w d (n+1)+r:ℕ)=decide (pivotRow A=some r):=by
  let w:=k+1
  let data_ (i:ℕ):ℕ:=if h:i<n+1 then (A ⟨i,h⟩ 0:Word w).val else 0
  have at_ (i:Fin (n+1)):data_ i=(A i 0:Word w).val:=dif_pos i.isLt
  have test:(fun i=>decide (0<data_ i))=pred_ A:=by
    funext i;by_cases h:i<n+1
    · let t:Fin (n+1):=⟨i,h⟩
      exact (congrArg (fun v=>decide (0<v)) (at_ t)).trans
        ((positive_word k (A t 0) (bound t)).trans (PermissionGaussianPivotBits.at_ A t).symm)
    · simp [data_,pred_,h]
  let p:=rows 0 m (PermissionGaussianPivotScan.code w d address (n+1))
  obtain ⟨old,_,found,marks⟩:=PermissionGaussianPivotScan.result w d address data_ (n+1) m
    (fun i hi=>fit ⟨i,hi⟩) (fun i hi=>by rw [show data_ i=(A ⟨i,hi⟩ 0:Word w).val from at_ ⟨i,hi⟩];exact ZMod.val_lt _)
    (fun i hi=>by rw [show data_ i=(A ⟨i,hi⟩ 0:Word w).val from at_ ⟨i,hi⟩];exact src ⟨i,hi⟩)
  rw [test] at found marks
  obtain ⟨keep,stored⟩:=collect w d (n+1) p
  simp only [code_,rows_append]
  have lo:d≤flags w d (n+1):=by unfold flags prefix_;omega
  refine ⟨fun i hi=>(keep i (hi.trans_le lo)).trans (old i hi),?_,?_⟩
  · exact (keep (prefix_ w d (n+1)) (Nat.lt_succ_self _)).trans (found.trans (by simpa using none_ A))
  · intro r;exact (stored r).trans ((marks r r.isLt).trans (pick A r))

#print axioms printed
#print axioms value
end Paper7.PermissionGaussianPivotTable
