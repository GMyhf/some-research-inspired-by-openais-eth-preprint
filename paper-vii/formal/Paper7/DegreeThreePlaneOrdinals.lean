import Paper7.DegreeThreeCompilerRequests

/-! Polynomially many source-ordinal scans over the actual one-hot
owner table. An address expression can use earlier ordinals in nested
sums, with a fixed ordinary file algorithm at every expression. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Ordinals
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open scoped BigOperators
attribute [local irreducible] Computes Prints
abbrev Input:=Compiler.Input
abbrev Vars (k:ℕ) (p:Input):=Fin k→Fin (Compiler.count p)
structure Readable {α:Type} {k:ℕ} (s:α→Word) (p:α→Input) (x:∀a,Vars k (p a)):Prop where
  src:Computes s (Compiler.raw∘p)
  addr:∀j,Numbers.N s (fun a=>(x a j).val)

def extend {α:Type} {k:ℕ} {s:α→Word} {p:α→Input} {x:∀a,Vars k (p a)} (h:Readable s p x):
    Readable (key s (n:=Compiler.count∘p)) (p∘Sigma.fst) (fun j=>Fin.cons j.2 (x j.1)) where
  src:=(source s (Compiler.count∘p)).then_ (h.src.reindex Sigma.fst)
  addr:=by
    intro j
    refine Fin.cases ?_ (fun i=>?_) j
    · exact ordinal s (Compiler.count∘p)
    · exact (source s (Compiler.count∘p)).then_ ((h.addr i).reindex Sigma.fst)

structure Term (k:ℕ) where
  eval:(p:Input)→Vars k p→ℕ
  compute:∀{α:Type}{s:α→Word}{p:α→Input}{x:∀a,Vars k (p a)},Readable s p x→Numbers.N s (fun a=>eval (p a) (x a))
variable {k:ℕ}
def num (n:ℕ):Term k:=⟨fun _ _=>n,fun _=>const _ n⟩
def nvars:Term k:=⟨fun p _=>p.n,fun h=>h.src.first⟩
def clauses:Term k:=⟨fun p _=>p.m,fun h=>h.src.second.first⟩
def count:Term k:=⟨fun p _=>Compiler.count p,fun h=>h.src.then_ (Compiler.count_file.reindex _)⟩
def index (i:Fin k):Term k:=⟨fun _ v=>(v i).val,fun h=>h.addr i⟩
def owner (i:Fin k):Term k where
  eval p v:=(Compiler.owner p (v i)).val
  compute:=by
    intro α s p x h
    have bank:Computes s (fun a=>PhysicalBank.raw (Compiler.owner (p a))):=h.src.second.second
    exact PhysicalBank.read (fun a=>Compiler.owner (p a)) bank h.src.first (fun a=>x a i) (h.addr i)
def plus_ (a b:Term k):Term k:=⟨fun p v=>a.eval p v+b.eval p v,fun h=>plus (a.compute h) (b.compute h)⟩
def mul_ (a b:Term k):Term k:=⟨fun p v=>a.eval p v*b.eval p v,fun h=>mul (a.compute h) (b.compute h)⟩
def minus_ (a b:Term k):Term k:=⟨fun p v=>a.eval p v-b.eval p v,fun h=>minus (a.compute h) (b.compute h)⟩
def less (a b yes no:Term k):Term k:=
  ⟨fun p v=>if decide (a.eval p v<b.eval p v) then yes.eval p v else no.eval p v,
    fun h=>chooseN (lt_ (a.compute h) (b.compute h)) (yes.compute h) (no.compute h)⟩
def equal (a b yes no:Term k):Term k:=
  ⟨fun p v=>if decide (a.eval p v=b.eval p v) then yes.eval p v else no.eval p v,
    fun h=>chooseN (equals (a.compute h) (b.compute h)) (yes.compute h) (no.compute h)⟩

theorem tally_sum (n:ℕ) (f:Fin n→ℕ):(List.ofFn (fun j=>tally (f j))).flatten=tally (∑j,f j):=by
  induction n with
  | zero=>simp [tally]
  | succ n ih=>
    rw [List.ofFn_succ,List.flatten_cons,Fin.sum_univ_succ]
    have h:=ih (fun j=>f j.succ)
    exact (congrArg (List.append (tally (f 0))) h).trans (List.replicate_add ..).symm

def total (body:Term (k+1)):Term k where
  eval p x:=∑i,body.eval p (Fin.cons i x)
  compute:=by
    intro α s p x h
    have f:=FiniteBatch.original (fun a (i:Fin (Compiler.count (p a)))=>tally (body.eval (p a) (Fin.cons i (x a))))
      (count.compute h) (body.compute (extend h))
    exact f.congr (fun a=>tally_sum (Compiler.count (p a)) _)
end Paper7.DegreeThreeHamiltonian.PlaneCross.Ordinals
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Ordinals.total
