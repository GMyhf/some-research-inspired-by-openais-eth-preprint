import Paper7.MainUniformHermiteWord
import Paper7.MainUniformJetTerms

/-! Reverse the fixed row of Hermite weights in a polynomial leaf. Its
single convolution with a complete node reads every original jet exactly
once and retains that node as a shared input to the final sum. -/
noncomputable section
namespace Paper7.MainUniform.ReverseWeights
open Postfix JetCompilation HermiteWord NativeDfsControl NativeDfsControl.Files Numbers Polynomial
open scoped BigOperators Polynomial

structure Row where
  Q : ℕ
  q : ℕ
  n : Fin Q
  W : ℕ
  room : HermiteEmitter.outputWidth Q (q+1) Q*(q+1)≤W
namespace Row
def query (p:Row) (j:Fin (p.q+1)):Hermite.Query:=⟨p.Q,p.q+1,p.n,j⟩
def record (p:Row) (j:Fin (p.q+1)):Entry:=⟨p.query j,p.W,p.room⟩
def term_ (p:Row):Term (p.q+1):=.atom (fun k=>(p.record k.rev).literal)
def params (p:Row):Fin 4→ℕ:=![p.Q,p.q,p.n.val,p.W]
def file (p:Row):Word:=tuple p.params
theorem get (j:Fin 4):N file (fun p=>p.params j):=(tuple_field params j).computes
abbrev At:=Σp:Row,Fin (p.q+1)
def src (x:At):Word:=pair x.1.file (tally x.2.val)
def entry (x:At):Entry:=x.1.record x.2.rev
theorem computed:Computes file (fun p=>p.term_.file):=by
  have count:N file (fun p=>p.q+1):=plus (get 1) (const file 1)
  have top:Computes src (file∘Sigma.fst):=(copy src).computes.first
  have pp (i:Fin 4):N src (fun z=>z.1.params i):=top.then_ ((get i).reindex Sigma.fst)
  have last_:N src (fun z=>z.2.rev.val):=by
    apply (minus (pp 1) (copy src).computes.second).congr;intro z;change tally (z.1.q-z.2.val)=tally (z.1.q+1-(z.2.val+1));apply congrArg tally;omega
  have ticket:Computes src (Entry.file∘entry):=(pp 3).both ((pp 0).both ((top.then_ (count.reindex Sigma.fst)).both ((pp 2).both last_)))
  exact Postfix.atom_ file (fun p=>p.q+1) _ count (ticket.then_ (Entry.computed.reindex entry))

theorem good (B m:ℕ) (p:Row):valid B p.W m p.term_:=fun j=>(p.record j.rev).good B m
theorem dot {S:Type} [CommRing S] [Algebra ℚ S] (p:Row) (x:ℕ→S) (t:Term (p.q+1)):
    (meaning p.W x (.binary true t p.term_)).coeff p.q=
      ∑j:Fin (p.q+1),algebraMap ℚ S (Hermite.Layer.coefficient (p.query j))*(meaning p.W x t).coeff j.val:=by
  change (meaning p.W x t*meaning p.W x p.term_).coeff p.q=_
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>(meaning p.W x t).coeff a*(meaning p.W x p.term_).coeff b)]
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl;intro j _
  let k:Fin (p.q+1):=⟨p.q-j.val,(Nat.sub_le p.q _).trans_lt (Nat.lt_succ_self _)⟩
  have f:k.rev=j:=by apply Fin.ext;change p.q+1-(p.q-j.val+1)=j.val;have h:=j.isLt;omega
  change (meaning p.W x t).coeff j.val*(atomPoly p.W x (fun h=>(p.record h.rev).literal)).coeff k.val=_
  have v:atomValue p.W x (p.record j).literal=algebraMap ℚ S (Hermite.Layer.coefficient (p.query j)):=(p.record j).value x
  rw [atom_coeff,f,v,mul_comm]
end Row
end Paper7.MainUniform.ReverseWeights
#print axioms Paper7.MainUniform.ReverseWeights.Row.computed
#print axioms Paper7.MainUniform.ReverseWeights.Row.dot
