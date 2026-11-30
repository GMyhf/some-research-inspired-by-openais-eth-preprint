import Paper7.DegreeThreePlaneSourceAddress

/-! A fixed ordinary printer reads only the two dimensions and the
original one-hot owner bank. The printed instruction stream traverses
source order and, within a phase, earlier crossing addresses in actual
physical order. The two-component and empty-list cases use the same program. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.SourceAddress
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf MainUniform MainUniform.Numbers Ordinals
open Physical NativeValueOracle
attribute [local irreducible] Computes Prints
structure Commands (k:ℕ) where
  eval:(p:Input)→Vars k p→List Op
  file:∀{α:Type}{s:α→Word}{p:α→Input}{x:∀a,Vars k (p a)},Readable s p x→Computes s (fun a=>erase (eval (p a) (x a)))
namespace Commands
variable {k:ℕ}
theorem join_bytes (a b:List Op):erase (a++b)=erase a++erase b:=by
  simp only [flat,List.map_append,List.flatten_append]
def empty:Commands k:=⟨fun _ _=>[],fun _=>(constant _ []).computes⟩
def one (a:Term k):Commands k:=⟨fun p v=>[.single (a.eval p v)],fun h=>Batch.split_chunk (a.compute h)⟩
def two (a b:Term k):Commands k:=⟨fun p v=>[.link (a.eval p v) (b.eval p v)],fun h=>Batch.link_chunk (a.compute h) (b.compute h)⟩
def append (a b:Commands k):Commands k where
  eval p v:=a.eval p v++b.eval p v
  file:=by
    intro α s p x h
    apply ((Capped.totalize (a.file h)).append (Capped.totalize (b.file h))).computes.congr
    intro z;exact (join_bytes ..).symm
def gate (f:Term k) (c:Commands k):Commands k where
  eval p v:=if f.eval p v=0 then [] else c.eval p v
  file:=by
    intro α s p x h
    apply (MaskFile.choose (Capped.totalize (equals (f.compute h) (const s 0))) (constant s []) (Capped.totalize (c.file h))).computes.congr
    intro a;by_cases go:f.eval (p a) (x a)=0 <;>simp [go,erase]

theorem all_bytes {n:ℕ} (f:Fin n→List Op):(List.ofFn (fun i=>erase (f i))).flatten=erase (List.ofFn f).flatten:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [List.ofFn_succ,List.flatten_cons,join_bytes,ih]
def scan (c:Commands (k+1)):Commands k where
  eval p v:=(List.ofFn (fun i=>c.eval p (Fin.cons i v))).flatten
  file:=by
    intro α s p x h
    have f:=FiniteBatch.original (fun a (i:Fin (Compiler.count (p a)))=>erase (c.eval (p a) (Fin.cons i (x a))))
      (count.compute h) (c.file (Ordinals.extend h))
    exact f.congr (fun a=>all_bytes _)
def four (f:Fin 4→Commands k):Commands k:=append (append (f 0) (f 1)) (append (f 2) (f 3))
end Commands
open Commands
variable {k:ℕ}
def trackCommands (i j:Fin k):Commands k:=gate (crossed_ i j) (four (fun r=>one (railSlot i j r)))
def linkCommands (i j:Fin k):Commands k:=gate (crossed_ i j)
  (four (fun r=>two (linkA i (delta i j r)) (linkB i (delta i j r))))
def phase (i:Fin k):Commands k:=append (scan (trackCommands i.succ 0))
  (append (scan (linkCommands i.succ 0)) (two (linkA i (times 4 (count_ i))) (clause_ i)))
def whole:Commands 0:=scan (scan (gate (same (ordinal_ 0) (elt 1)) (phase 0)))
def ops (p:Input):List Op:=whole.eval p Fin.elim0

theorem original:Computes Compiler.raw (fun p=>erase (ops p)):=
  whole.file (p:=id) (x:=fun _=>Fin.elim0) ⟨(copy Compiler.raw).computes,fun j=>Fin.elim0 j⟩
end Paper7.DegreeThreeHamiltonian.PlaneCross.SourceAddress
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.SourceAddress.original
