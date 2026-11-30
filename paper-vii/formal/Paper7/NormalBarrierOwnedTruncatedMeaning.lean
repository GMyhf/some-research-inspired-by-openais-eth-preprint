import Paper7.NormalBarrierOwnedTruncatedEntry
import Paper7.NormalBarrierOwnedEntryMeaning
import Paper7.NormalBarrierOwnedLocals
import Paper7.DenseTaperedBatch

/-! The physical private fold is exactly an original owner's weighted
local entry. Its Boolean tests are supplied by the actual source
circuits, including their explicit input port order. -/
noncomputable section
namespace Paper7.NormalBarrier.OwnedTruncatedMeaning
open NativeDfsLeaf NativeDfsLeaf.RingFiles CircuitEncoding Fingerprint OwnedLocals
open scoped BigOperators Classical
variable {E S : Type} [Fintype E] [Fintype S] [DecidableEq S] {w : ℕ}

def job {H : Model E S w} {s : S} (P : Presentation H s)
    (scale precision ell : ℕ) (z : Fin w→Element scale precision ell) (ps : Local H.endpt s) : OwnedTruncatedEntry.Job where
  scale:=scale
  precision:=precision
  ell:=ell
  ports:=P.ports
  hidden:=H.hidden s
  factors:=w+1
  input:=P.encode ps
  atoms:=Fin.cases ⟨P.accept,0,1⟩ (fun i=>⟨P.witness i,1,if H.owner i=s then z i else 1⟩)

omit [Fintype E] [Fintype S] in
theorem assignment {H : Model E S w} {s : S} (P : Presentation H s)
    (scale precision ell : ℕ) (z : Fin w→Element scale precision ell) (ps : Local H.endpt s) (bs : Fin (H.hidden s)→Bool) :
    (∏j,(job P scale precision ell z ps).term bs j)=term H z s ps bs := by
  change (∏j : Fin (w+1),(job P scale precision ell z ps).term bs j)=term H z s ps bs
  rw [Fin.prod_univ_succ]
  change (if P.accept.eval (Fin.append (P.encode ps) bs) then 1 else 0)*
    (∏i : Fin w,if (P.witness i).eval (Fin.append (P.encode ps) bs)
      then (if H.owner i=s then z i else 1) else 1)=_
  rw [P.accept_correct]
  unfold term
  apply congrArg ((if H.table s ps bs then 1 else 0)*·)
  rw [Finset.prod_coe_sort (Finset.univ.filter (fun i : Fin w=>H.owner i=s))
    (fun i=>if H.bit s i ps bs then z i else 1)]
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl;intro i _
  rw [P.witness_correct]
  by_cases own:H.owner i=s <;>cases H.bit s i ps bs <;>simp [own]

omit [Fintype E] [Fintype S] in
theorem entry {H : Model E S w} {s : S} (P : Presentation H s)
    (scale precision ell : ℕ) (z : Fin w→Element scale precision ell) (ps : Local H.endpt s) :
    (job P scale precision ell z ps).value=OwnedLocals.entry H z s ps := by
  unfold OwnedTruncatedEntry.Job.value OwnedLocals.entry
  exact Finset.sum_congr rfl (fun bs _=>assignment P scale precision ell z ps bs)

structure Given where
  model : Model E S w
  site : S
  program : Presentation model site
  scale : ℕ
  precision : ℕ
  ell : ℕ
  weights : Fin w→Element scale precision ell
  ports : Local model.endpt site
def Given.job (a : Given (E:=E) (S:=S) (w:=w)) := OwnedTruncatedMeaning.job a.program a.scale a.precision a.ell a.weights a.ports
def Given.source (a : Given (E:=E) (S:=S) (w:=w)) := a.job.source
def Given.answer (a : Given (E:=E) (S:=S) (w:=w)) := block a.scale a.precision a.ell (OwnedLocals.entry a.model a.weights a.site a.ports)

omit [Fintype E] [Fintype S] in
theorem local_weighted_sum : DensePacketRing.Timed
    (Given.source (E:=E) (S:=S) (w:=w)) Given.answer (fun a=>2^(a.model.hidden a.site)+1) := by
  apply (OwnedTruncatedEntry.timed.reindex Given.job).congr_
  intro a
  change block a.scale a.precision a.ell a.job.value=block a.scale a.precision a.ell (OwnedLocals.entry a.model a.weights a.site a.ports)
  exact congrArg (block a.scale a.precision a.ell) (entry a.program a.scale a.precision a.ell a.weights a.ports)

end Paper7.NormalBarrier.OwnedTruncatedMeaning
#print axioms Paper7.NormalBarrier.OwnedTruncatedMeaning.entry
#print axioms Paper7.NormalBarrier.OwnedTruncatedMeaning.local_weighted_sum
