import Paper7.WordMultiTapeCountedSpace

/-! A fixed printer may use the measured output length of another
fixed printer as an ordinary numerical parameter. The internal stream
is counted with unit-speed head moves and the fresh head is cleared. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Counted
variable {a b k K : ℕ}

theorem more_before (w : Space K (a+2+b)) (p : Fin k→Fin K) (out:Before p w):Before (extended p w) (nextSpace w):=by
  intro i;refine Fin.lastCases ?_ (fun j=>?_) i
  · change (extended p w (Fin.last k)).val<w.first+(a+2)
    simp [extended,result,extent];omega
  · change (extended p w j.castSucc).val<w.first+(a+2)
    simp only [extended,Fin.lastCases_castSucc];have:=out j;omega

theorem remaining (w : Space K (a+2+b)) (s : Store Z K) (clean:Clear s w) (v : ℕ):Clear (s.set (result w) v) (nextSpace w):=by
  intro i
  have ne:(nextSpace w).slot i≠result w:=by intro e;have:=congrArg Fin.val e;change w.first+(a+2)+i.val=w.first+a+1 at this;omega
  rw [Store.set];change (if (nextSpace w).slot i=result w then v else s.reg ((nextSpace w).slot i))=0
  rw [if_neg ne]
  have old:=clean ⟨a+2+i.val,by have:=i.isLt;omega⟩
  change s.reg ⟨w.first+(a+2+i.val),_⟩=0 at old
  change s.reg ⟨w.first+(a+2)+i.val,_⟩=0;simpa only [Nat.add_assoc] using old

theorem registers_ (w : Space K (a+2+b)) (p : Fin k→Fin K) (s : Store Z K) (out:Before p w) (v : ℕ):
    (s.set (result w) v).reg ∘ extended p w=extend (s.reg ∘ p) v:=by
  funext i;refine Fin.lastCases ?_ (fun j=>?_) i
  · simp [extended,extend,Store.set,update]
  · have ne:p j≠result w:=by intro e;have:=congrArg Fin.val e;change (p j).val=w.first+a+1 at this;have:=out j;omega
    simp [extended,extend,Store.set,update,ne]

theorem finished (w : Space K (a+2+b)) (s : Store Z K) (clear_:Clear s w) (v : ℕ) (xs : List Z):
    (write (s.set (result w) v) xs).set (result w) 0=write s xs:=by
  apply Store.extensional
  · intro i;by_cases eq:i=result w <;>simp [write,Store.set,update,eq,raw_count_zero s w clear_]
  · rfl

def program (A : Printer X k) (B : Printer Z (k+1)) (p : Fin k→Fin K) (w : Space K (A.scratch+2+B.scratch)):Stmt Z K:=
  .seq (sourceStmt A p w) (.seq (B.stmt (extended p w) (nextSpace w)) (clear (result w)))

def cost (a b : Fee):Fee:=.add a (.add ((.add .input a : Fee).subst b) (.add (.mul (.fixed 2) a) (.fixed 1)))

theorem runs (A : Printer X k) (B : Printer Z (k+1)) (p : Fin k→Fin K) (w : Space K (A.scratch+2+B.scratch))
    (s : Store Z K) (N : ℕ) (outer:Before p w) (clean:Clear s w) (limit:Limited s p N):
    ∃t,t≤(cost A.fee B.fee).eval N ∧ Does (program A B p w) s t
      (write s (B.text (extend (s.reg ∘ p) (A.text (s.reg ∘ p)).length))):=by
  let v:=s.reg ∘ p;let l:=(A.text v).length;let H:=N+A.fee.eval N
  obtain ⟨u,hu,hlen,test⟩:=measured A p w s N outer clean limit
  let S:=s.set (result w) l
  have vals:S.reg ∘ extended p w=extend v l:=registers_ w p s outer l
  have limits:Limited S (extended p w) H:=by
    intro i;change (S.reg ∘ extended p w) i≤H;rw [vals]
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [extend,Fin.lastCases_last];change l≤N+A.fee.eval N
      exact (hlen.trans hu).trans (Nat.le_add_left ..)
    · simp only [extend,Fin.lastCases_castSucc];exact (limit j).trans (Nat.le_add_right ..)
  obtain ⟨t,ht,runB⟩:=B.run (extended p w) (nextSpace w) S H (more_before w p outer) (remaining w s clean l) limits
  rw [vals] at runB
  let xs:=B.text (extend v l)
  have end_:=cleared (write S xs) (result w)
  have pos:(write S xs).reg (result w)=l:=by simp [S,write,Store.set,update]
  rw [pos,finished w s clean l xs] at end_
  refine ⟨_,?_,Does.seq test (Does.seq runB end_)⟩
  unfold cost;rw [Fee.eval,Fee.eval,Fee.eval_subst]
  change u+(t+(2*l+1))≤A.fee.eval N+(B.fee.eval H+(2*A.fee.eval N+1))
  change l≤u at hlen;omega

def withLength (A : Printer X k) (B : Printer Z (k+1)):Printer Z k where
  scratch:=A.scratch+2+B.scratch
  fee:=cost A.fee B.fee
  text v:=B.text (extend v (A.text v).length)
  stmt:=program A B
  run:=runs A B

def ifEmpty (test : Printer X k) (yes no : Printer Z k):Printer Z k:=
  withLength test (ifZero (Fin.last k) (pull Fin.castSucc yes) (pull Fin.castSucc no))

theorem empty_test [DecidableEq X] (test : Printer X k) (yes no : Printer Z k) (v : Fin k→ℕ):
    (ifEmpty test yes no).text v=if test.text v=[] then yes.text v else no.text v:=by
  have keep (j : ℕ):extend v j ∘ Fin.castSucc=v:=by funext i;simp [extend]
  simp only [ifEmpty,withLength,ifZero,pull,keep]
  simp [extend,Fin.lastCases_last]

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Counted
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Counted.runs
