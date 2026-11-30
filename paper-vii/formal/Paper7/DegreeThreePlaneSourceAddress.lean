import Paper7.DegreeThreePlaneOrdinals
import Paper7.DegreeThreePlaneOrder
import Paper7.DegreeThreePlaneBatchFile

/-! Closed address programs for the entire original occurrence routing.
Every comparison and bounded sum scans the source owner bank. The
latest earlier split determines the remaining segment of an old rail. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.SourceAddress
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open Ordinals
attribute [local irreducible] Computes Prints
variable {k:ℕ}
def flag (a b:Term k):Term k:=less a b (num 1) (num 0)
def same (a b:Term k):Term k:=equal a b (num 1) (num 0)
def elt (i:Fin k):Term k:=index i
def key_ (i:Fin k):Term k:=plus_ (mul_ count (owner i)) (elt i)
def prior (i j:Fin k):Term k:=flag (key_ i) (key_ j)
def crossed_ (i j:Fin k):Term k:=mul_ (prior j i) (flag (elt j) (elt i))
def ordinal_ (i:Fin k):Term k:=total (prior 0 i.succ)
def count_ (i:Fin k):Term k:=total (crossed_ i.succ 0)
def earlier (i j:Fin k):Term k:=total (mul_ (crossed_ i.succ 0) (flag (elt 0) (elt j.succ)))
def times (c:ℕ) (s:Term k):Term k:=mul_ (num c) s
def vertices:Term k:=plus_ (plus_ (times 2 nvars) (times 12 clauses)) (num 3)
def baseSlots:Term k:=plus_ vertices (plus_ nvars (times 6 clauses))
def slots (i:Fin k):Term k:=plus_ baseSlots (total (mul_ (prior 0 i.succ) (plus_ (num 14) (times 72 (count_ 0)))))
def delta (i j:Fin k) (r:Fin 4):Term k:=plus_ (times 4 (earlier i j)) (num r.val)
def variable_ (i:Fin k):Term k:=plus_ vertices (owner i)

def clause_ (i:Fin k):Term k where
  eval p v:=((Initial.record p.n p.m).signal (Initial.labelIds p.n p.m (.inr (finProdFinEquiv.symm (v i))))).val
  compute:=by
    intro α s p x h
    let dims:=fun a:α=>((p a).n,(p a).m)
    have data_:Computes s (Initial.header∘dims):=h.src.first.both h.src.second.first
    have g:=data_.then_ (Initial.original.reindex dims)
    have ix:Numbers.N s (fun a=>(Initial.labelIds (p a).n (p a).m (.inr (finProdFinEquiv.symm (x a i)))).val):=by
      apply (plus h.src.first (h.addr i)).congr;intro a
      let q:=finProdFinEquiv.symm (x a i)
      change tally ((p a).n+(x a i).val)=tally ((Initial.labelIds (p a).n (p a).m (.inr (q.1,q.2))).val)
      rw [Initial.clause_label]
      exact congrArg (fun j=>tally ((p a).n+j)) (congrArg Fin.val (finProdFinEquiv.apply_symm_apply (x a i))).symm
    exact PhysicalGraph.signal_index (g:=fun a=>Initial.record (p a).n (p a).m) g _ ix

def reuse (i h:Fin k):Term k:=mul_ (prior h i) (same (owner h) (owner i))
def hasLater (good:∀{l},Fin l→Fin l→Term l) (i h:Fin k):Term k:=
  total (mul_ (good i.succ 0) (prior h.succ 0))
def lastUse (i h:Fin k):Term k:=mul_ (reuse i h) (same (hasLater reuse i h) (num 0))
def leftSlot (i:Fin k):Term k:=plus_ (mul_ (same (total (reuse i.succ 0)) (num 0)) (variable_ i))
  (total (mul_ (lastUse i.succ 0) (plus_ (plus_ (slots 0) (times 16 (count_ 0))) (num 1))))
def recuts (i j h:Fin k):Term k:=mul_ (prior h i) (crossed_ h j)
def lastCut (i j h:Fin k):Term k:=mul_ (recuts i j h)
  (same (total (mul_ (recuts i.succ j.succ 0) (prior h.succ 0))) (num 0))
def railSlot (i j:Fin k) (r:Fin 4):Term k:=plus_
  (mul_ (same (total (recuts i.succ j.succ 0)) (num 0))
    (plus_ (plus_ (slots j) (times 72 (count_ j))) (num (rung r).val)))
  (total (mul_ (lastCut i.succ j.succ 0)
    (plus_ (plus_ (slots 0) (times 4 (delta 0 j.succ r))) (num (if r.val%2=1 then 3 else 0)))))
def linkA (i:Fin k) (ordinal:Term k):Term k:=equal ordinal (num 0) (leftSlot i)
  (plus_ (plus_ (slots i) (times 4 (minus_ ordinal (num 1)))) (num 2))
def linkB (i:Fin k) (ordinal:Term k):Term k:=equal ordinal (times 4 (count_ i)) (clause_ i)
  (plus_ (plus_ (slots i) (times 4 ordinal)) (num 1))
end Paper7.DegreeThreeHamiltonian.PlaneCross.SourceAddress
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.SourceAddress.railSlot
