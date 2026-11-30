import Paper7.NormalBarrierOwnedTruncatedMeaning
import Paper7.NormalBarrierOwnedPins

/-! A positive pin changes only the false branch of its unique owner's
original witness test to zero. It needs neither an additional port nor
a newly supplied circuit. -/
noncomputable section
set_option maxHeartbeats 100000
namespace Paper7.NormalBarrier.OwnedTruncatedMeaning
open NativeDfsLeaf NativeDfsLeaf.RingFiles CircuitEncoding Fingerprint OwnedLocals
open scoped BigOperators Classical
variable {E S : Type} [Fintype E] [Fintype S] [DecidableEq S] {w : ℕ}

def pinJob {H : Model E S w} {s : S} (P : Presentation H s) (i : Fin w)
    (scale precision ell : ℕ) (z : Fin w→Element scale precision ell) (ps : Local H.endpt s) : OwnedTruncatedEntry.Job where
  scale:=scale
  precision:=precision
  ell:=ell
  ports:=P.ports
  hidden:=H.hidden s
  factors:=w+1
  input:=P.encode ps
  atoms:=Fin.cases ⟨P.accept,0,1⟩ (fun j=>⟨P.witness j,
    if H.owner j=s ∧ j=i then 0 else 1,if H.owner j=s then z j else 1⟩)

omit [Fintype E] [Fintype S] in
theorem pin_assignment {H : Model E S w} {s : S} (P : Presentation H s) (i : Fin w)
    (scale precision ell : ℕ) (z : Fin w→Element scale precision ell) (ps : Local H.endpt s) (bs : Fin (H.hidden s)→Bool) :
    (∏j,(pinJob P i scale precision ell z ps).term bs j)=term (pin H i) z s ps bs := by
  let old:=job P scale precision ell z ps
  let new_:=pinJob P i scale precision ell z ps
  by_cases own:H.owner i=s
  · cases hi:H.bit s i ps bs with
    | false=>
        have zero:(new_.term bs i.succ)=0:=by
          change (if (P.witness i).eval (Fin.append (P.encode ps) bs) then
            (if H.owner i=s then z i else 1) else (if H.owner i=s ∧ i=i then 0 else 1))=0
          rw [P.witness_correct,hi]
          simp [own]
        rw [show (∏j,new_.term bs j)=0 from Finset.prod_eq_zero (Finset.mem_univ i.succ) zero]
        simp [term,pin,own,hi]
    | true=>
        have same:∀j,new_.term bs j=old.term bs j:=by
          intro j
          refine Fin.cases rfl (fun k=>?_) j
          change (if (P.witness k).eval _ then _ else _)=_
          by_cases eq_:k=i
          · subst k
            change (if (P.witness i).eval (Fin.append (P.encode ps) bs) then
              (if H.owner i=s then z i else 1) else (if H.owner i=s ∧ i=i then 0 else 1))=
              (if (P.witness i).eval (Fin.append (P.encode ps) bs) then (if H.owner i=s then z i else 1) else 1)
            rw [P.witness_correct,hi];rfl
          · simp only [pinJob,job,OwnedTruncatedEntry.Job.term,OwnedTruncatedEntry.Atom.value,Fin.cases_succ,
              eq_,and_false,if_false,new_,old]
        rw [Finset.prod_congr rfl (fun j _=>same j),assignment]
        simp only [term,pin,own,if_true,hi,Bool.and_true]
  · have same:∀j,new_.term bs j=old.term bs j:=by
      intro j
      refine Fin.cases rfl (fun k=>?_) j
      have off:¬(H.owner k=s ∧ k=i):=fun h=>own (h.2 ▸ h.1)
      simp only [new_,old,pinJob,job,OwnedTruncatedEntry.Job.term,OwnedTruncatedEntry.Atom.value,
        Fin.cases_succ,off,if_false]
    rw [Finset.prod_congr rfl (fun j _=>same j),assignment]
    simp only [term,pin,own,if_false,Bool.and_true]

omit [Fintype E] [Fintype S] in
theorem pin_entry {H : Model E S w} {s : S} (P : Presentation H s) (i : Fin w)
    (scale precision ell : ℕ) (z : Fin w→Element scale precision ell) (ps : Local H.endpt s) :
    (pinJob P i scale precision ell z ps).value=OwnedLocals.entry (pin H i) z s ps := by
  unfold OwnedTruncatedEntry.Job.value OwnedLocals.entry
  exact Finset.sum_congr rfl (fun bs _=>pin_assignment P i scale precision ell z ps bs)

end Paper7.NormalBarrier.OwnedTruncatedMeaning
#print axioms Paper7.NormalBarrier.OwnedTruncatedMeaning.pin_entry
