import Paper7.AlgebraBridgeOrdinarySubset
import Paper7.MainUniformLabelSampling

/-! Actual prefix counts, compact vertex ranks and inverse rank reads
from a supplied bitmap. All sums traverse the original n entries and
all comparisons use occupied unary integer fields. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

structure Mask where
  n:ℕ
  positive:0<n
  active:Fin n→Bool

namespace Mask
def raw (p:Mask):Word:=pair (tally p.n) (table p.active)
def members (p:Mask):Finset (Fin p.n):=Finset.univ.filter (fun i=>p.active i=true)

theorem mem_iff (p:Mask) (i:Fin p.n):i∈p.members ↔ p.active i=true:=by
  simp only [members,Finset.mem_filter,Finset.mem_univ,true_and]

theorem cardinal_sum (p:Mask):p.members.card=∑i:Fin p.n,if p.active i=true then 1 else 0:=by
  simp only [Finset.sum_boole,Nat.cast_id,members]

theorem count_file:N raw (fun p=>p.members.card):=by
  let ctx:=fun p:Σm:Mask,Fin m.n=>pair p.1.raw (tally p.2.val)
  have bit:=table_read (fun p:Σm:Mask,Fin m.n=>p.1.n) (fun p=>p.1.active) Sigma.snd
    (copy ctx).computes.second (copy ctx).computes.first.second
  have vals:=chooseN bit (const ctx 1) (const ctx 0)
  apply (Labels.sumFin raw Mask.n (fun p i=>if p.active i=true then 1 else 0)
    Mask.positive (copy raw).computes.first vals).congr
  exact fun p=>congrArg tally (cardinal_sum p).symm

variable {α:Type} (s:α→Word) (p:α→Mask) (actual:Computes s (fun x=>(p x).raw))
include actual

theorem position_file (x:(a:α)→Fin (p a).n) (ix:N s (fun a=>(x a).val)):
    N s (fun a=>Subset.position (p a).members (x a)):=by
  let ctx:=fun q:Σa,Fin (p a).n=>pair (s q.1) (tally q.2.val)
  have source:Computes ctx (s∘Sigma.fst):=(copy ctx).computes.first
  have data_:Computes ctx (fun q=>(p q.1).raw):=source.then_ (actual.reindex Sigma.fst)
  have j:N ctx (fun q=>q.2.val):=(copy ctx).computes.second
  have target:N ctx (fun q=>(x q.1).val):=source.then_ (ix.reindex Sigma.fst)
  have bit:=table_read (fun q:Σa,Fin (p a).n=>(p q.1).n) (fun q=>(p q.1).active) Sigma.snd j data_.second
  have flags:=chooseN (and_ bit (lt_ j target)) (const ctx 1) (const ctx 0)
  have vals:N ctx (fun q=>if q.2∈(p q.1).members ∧ q.2<x q.1 then 1 else 0):=by
    apply flags.congr
    intro q
    simp only [Bool.and_eq_true,decide_eq_true_eq,mem_iff,Fin.lt_def]
  apply (Labels.sumFin s (fun a=>(p a).n) (fun a j=>if j∈(p a).members ∧ j<x a then 1 else 0)
    (fun a=>(p a).positive) actual.first vals).congr
  exact fun a=>congrArg tally (Subset.position_sum (p a).members (x a)).symm

theorem select_file (i:(a:α)→Fin (p a).members.card) (index:N s (fun a=>(i a).val)):
    N s (fun a=>(Subset.number (p a).members (i a)).val):=by
  let ctx:=fun q:Σa,Fin (p a).n=>pair (s q.1) (tally q.2.val)
  have source:Computes ctx (s∘Sigma.fst):=(copy ctx).computes.first
  have data_:Computes ctx (fun q=>(p q.1).raw):=source.then_ (actual.reindex Sigma.fst)
  have j:N ctx (fun q=>q.2.val):=(copy ctx).computes.second
  have rank:=position_file ctx (p∘Sigma.fst) data_ Sigma.snd j
  have target:N ctx (fun q=>(i q.1).val):=source.then_ (index.reindex Sigma.fst)
  have bit:=table_read (fun q:Σa,Fin (p a).n=>(p q.1).n) (fun q=>(p q.1).active) Sigma.snd j data_.second
  have flags:=chooseN (and_ bit (equals rank target)) j (const ctx 0)
  have vals:N ctx (fun q=>if q.2∈(p q.1).members ∧ Subset.position (p q.1).members q.2=(i q.1).val
      then q.2.val else 0):=by
    apply flags.congr
    intro q
    simp only [Bool.and_eq_true,decide_eq_true_eq,mem_iff,Function.comp_apply]
  apply (Labels.sumFin s (fun a=>(p a).n)
    (fun a j=>if j∈(p a).members ∧ Subset.position (p a).members j=(i a).val then j.val else 0)
    (fun a=>(p a).positive) actual.first vals).congr
  exact fun a=>congrArg tally (Subset.selected_sum (p a).members (i a))

end Mask
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.Mask.position_file
#print axioms Paper7.PermissionBridgeOrdinary.Mask.select_file
