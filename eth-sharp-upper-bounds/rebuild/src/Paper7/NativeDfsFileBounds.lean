import Paper7.NativeDfsMeteredMesh
import Paper7.NativeGraphOriginalSize
/-! Uniform bounds for the actual DFS byte grammars. The scale may
be the original root file of every path in a family, rather than the
file of its immediate parent. -/
namespace Paper7.NativeDfsActive.Storage
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter NativeGraphQuery

variable {α:Type u} {β:Type v}

def Small (N val:α→ℕ):Prop:=∃C e:ℕ,∀x,val x≤C*(N x+1)^e

namespace Small
variable {N a b c:α→ℕ}

theorem same (N:α→ℕ):Small N N:=⟨1,1,by intro x;simp⟩
theorem const (N:α→ℕ) (a:ℕ):Small N (fun _=>a):=⟨a,0,by simp⟩
theorem of_le (h:Small N a) (le:∀x,b x≤a x):Small N b:=by obtain ⟨C,e,q⟩:=h;exact ⟨C,e,fun x=>(le x).trans (q x)⟩
theorem reindex (h:Small N a) (f:β→α):Small (N∘f) (a∘f):=by obtain ⟨C,e,v⟩:=h;exact ⟨C,e,fun x=>v (f x)⟩
theorem add (h:Small N a) (j:Small N b):Small N (fun x=>a x+b x):=by
  obtain ⟨A,k,ha⟩:=h;obtain ⟨B,l,hb⟩:=j
  have p:PolyBound (fun n=>A*(n+1)^k+B*(n+1)^l):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,hp⟩:=p;exact ⟨C,e,fun x=>(Nat.add_le_add (ha x) (hb x)).trans (hp _)⟩
theorem mul (h:Small N a) (j:Small N b):Small N (fun x=>a x*b x):=by
  obtain ⟨A,k,ha⟩:=h;obtain ⟨B,l,hb⟩:=j
  refine ⟨A*B,k+l,fun x=>(Nat.mul_le_mul (ha x) (hb x)).trans_eq ?_⟩;rw [pow_add];ring

theorem polynomial (h:Small N a) (C e:ℕ):Small N (fun x=>C*(a x+1)^e):=by
  obtain ⟨A,k,ha⟩:=h
  have p:PolyBound (fun n=>C*(A*(n+1)^k+1)^e):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨R,l,hr⟩:=p
  exact ⟨R,l,fun x=>(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (ha x) 1) _)).trans (hr _)⟩

theorem written {a b:α→Word} (h:Small N (fun x=>(a x).length)) (p:Prints a b):Small N (fun x=>(b x).length):=by
  obtain ⟨C,e,cap⟩:=p.size_bound;exact (h.polynomial C e).of_le cap

theorem pair {a b:α→Word} (h:Small N (fun x=>(a x).length)) (j:Small N (fun x=>(b x).length)):
    Small N (fun x=>(Files.pair (a x) (b x)).length):=by
  simp only [Product.pair_size];exact (((const N 2).mul h).add j).add (const _ 1)

theorem tuple {v:α→Fin k→ℕ} (h:∀i,Small N (fun x=>v x i)):Small N (fun x=>(Files.tuple (v x)).length):=by
  induction k with
  | zero=>exact const N 0
  | succ k ih=>
    apply pair
    · simpa only [tally,List.length_replicate] using h 0
    · exact ih (fun i=>h i.succ)

theorem raw {v:α→Fin k→ℕ} {a:α→Word} (hk:k≤252) (h:∀i,Small N (fun x=>v x i))
    (bytes:Small N (fun x=>(a x).length)):Small N (fun x=>(rawSource hk (v x) (a x)).length):=by
  have head (j:ℕ) (le:j≤k):Small N (fun x=>fieldSum (v x) j le):=by
    induction j with
    | zero=>exact const N 0
    | succ j ih=>exact (ih (by omega)).add (h ⟨j,le⟩)
  change Small N (fun x=>(Fields.bits (RawFamily.binarySource hk (v x) (a x))).length)
  simp only [Fields.bits,List.length_ofFn,wire_size]
  exact (const N 8).mul (((head k le_rfl).add bytes).add (const N 1))

theorem list (xs:α→List β) (f:α→β→Word) (n:Small N (fun x=>(xs x).length))
    (items:Small (fun i:{p:α×β//p.2∈xs p.1}=>N i.val.1) (fun i=>(f i.val.1 i.val.2).length)):
    Small N (fun x=>((xs x).flatMap (f x)).length):=by
  obtain ⟨C,e,bytes⟩:=items
  apply (n.mul ((same N).polynomial C e)).of_le;intro x
  have bound (l:List β) (inside:∀v∈l,v∈xs x):(l.flatMap (f x)).length≤l.length*(C*(N x+1)^e):=by
    induction l with
    | nil=>simp
    | cons y rest ih=>
      have h:=bytes ⟨(x,y),inside y List.mem_cons_self⟩
      have tail:=ih (fun v hv=>inside v (List.mem_cons_of_mem _ hv))
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      exact (Nat.add_le_add h tail).trans_eq (Nat.add_comm ..)
  exact bound (xs x) (fun _ h=>h)
end Small
end Paper7.NativeDfsActive.Storage
#print axioms Paper7.NativeDfsActive.Storage.Small.raw
#print axioms Paper7.NativeDfsActive.Storage.Small.list
