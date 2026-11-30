import Paper7.NativeDfsLinkOriginal

/-! Polynomially many true head steps for each fixed composition of
standard-word transformations. A typed object describes correctness
on its encoding, never a parameter passed to the physical machine. -/
noncomputable section
namespace Paper7.NativeDfsControl.Files
open NativeDfsControl.Parts NativeDfsNetwork.Directory.Creation.Assemble NativeDfsNetwork.Directory.File.Named
open NativePhysicalSlots.Stream NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
abbrev Word:=List Bool
abbrev pair:=Counter.Tagged.pairWord

def Prints {α:Type u} (src out:α→Word):Prop:=
  ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^e) ∧
    ∀a,f (Fields.word (src a))=Fields.word (out a)

theorem Prints.reindex {α:Type u} {β:Type v} {x y:α→Word} (p:Prints x y) (map_:β→α):
    Prints (x∘map_) (y∘map_):=by
  obtain ⟨D,o,f,A,e,clk,ok⟩:=p
  exact ⟨D,o,f,A,e,clk,fun i=>ok (map_ i)⟩

theorem Prints.concurrent {α:Type u} {a b:α→Word} (x:Prints a b):Prints a (fun i=>pair (b i) (a i)):=by
  obtain ⟨D,o,f,A,e,clk,ok⟩:=x
  obtain ⟨B,d,run_⟩:=NativeDfsNetwork.Directory.Creation.packed_poly clk
  refine ⟨_,_,_,B,d,run_,?_⟩;intro i;unfold PairMedia.combined;rw [ok,Fields.bits_word,Fields.bits_word]

theorem Prints.then_ {α:Type u} {a b c:α→Word} (x:Prints a b) (y:Prints b c):Prints a c:=by
  obtain ⟨D,d,f,A,e,l,pre⟩:=x;obtain ⟨R,r,g,B,h,q,post⟩:=y
  obtain ⟨J,k,joined⟩:=NativeGraphProgram.composed l q
  refine ⟨_,_,_,J,k,joined,?_⟩;intro i;change g (f _)=_;rw [pre,post]

def bound:Term 1:=count.plus (.constant 1)
theorem primitive {α:Type u} (x y:α→Word) (p:Plan 1)
    (all_:∀i,let xs:=x i;let v:=fun _:Fin 1=>xs.length
      text_ (xs.length+1) (memory xs) (xs.length+1) p v=y i):Prints x y:=by
  obtain ⟨D,o,f,A,e,clk,code⟩:=CircuitBlocks.Boundary.Emit.plain_plan .empty p bound bound
  refine ⟨D,o,f,A,e,clk,?_⟩;intro i
  have out:=code (Fields.word (x i)) (Nat.zero_lt_succ _)
  simp only [Fields.bits_word,Family.rows,rows] at out
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (out.trans (all_ i)))

theorem original (xs:Word):Has source (fun _:Fin 1=>xs.length) (memory xs) xs.length xs:=
  ⟨rfl,by change 0+xs.length≤xs.length;omega,memory_view xs⟩

theorem fst_ {α:Type u} (a b:α→Word):Prints (fun i=>pair (a i) (b i)) a:=by
  obtain ⟨D,o,f,C,e,p,h⟩:=NativeDfsNetwork.Directory.Creation.Assemble.project
  exact ⟨D,o,f,C,e,p,fun i=>h _ _⟩

theorem snd_ {α:Type u} (a b:α→Word):Prints (fun i=>pair (a i) (b i)) b:=by
  apply primitive _ _ (tagged source (second source).copy_);intro i
  let x:=pair (a i) (b i);let n:=x.length;let v:=fun _:Fin 1=>n;let m:=memory x
  have h:=pair_within (original x) (n+1) (n+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) (second source).copy_
  exact h.1.trans ((h.2.2.raise (Nat.le_succ _)).copied (n+1) (by have:=h.2.2.room;omega))

def pairParts (a b:Span k):Plan k:=paired a.copy_ b.copy_
theorem printed_pair (a b:Span k) (v:Fin k→ℕ) (m:ℤ→Bool) (N:ℕ) (x y:Word)
    (left:Has a v m N x) (right:Has b v m N y):
    text_ (N+1) m (N+1) (pairParts a b) v=pair x y:=by
  rw [pairParts,makes_pair,(left.raise (Nat.le_succ _)).copied (N+1) (by have:=left.room;omega),
    (right.raise (Nat.le_succ _)).copied (N+1) (by have:=right.room;omega)]

def discardLast:Plan 1:=tagged source (tagged (second source) (pairParts (first source).up (first (second source))))
theorem trimmed {α:Type u} (a b c:α→Word):Prints (fun i=>pair (a i) (pair (b i) (c i))) (fun i=>pair (a i) (b i)):=by
  apply primitive _ _ discardLast;intro i
  let x:=pair (a i) (pair (b i) (c i));let n:=x.length
  let v:=fun _:Fin 1=>n;let m:=memory x
  let inner:=pairParts (first source).up (first (second source))
  have h:=pair_within (original x) (n+1) (n+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) (tagged (second source) inner)
  have c:=pair_within h.2.2 (n+1) (n+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) inner
  exact h.1.trans (c.1.trans (printed_pair _ _ _ m n _ _ (h.2.1.lift _) c.2.1))

theorem Prints.both {α:Type u} {s a b:α→Word} (p:Prints s a) (q:Prints s b):
    Prints s (fun i=>pair (a i) (b i)):=by
  have rights:=q.concurrent
  have left:Prints (fun i=>pair (b i) (s i)) a:=(snd_ b s).then_ p
  exact (rights.then_ left.concurrent).then_ (trimmed a b s)

theorem joined {α:Type u} (a b:α→Word):Prints (fun i=>pair (a i) (b i)) (fun i=>a i++b i):=by
  let body:Plan 2:=.seq (first source).copy_ (second source).copy_
  apply primitive _ _ (tagged source body);intro i
  let x:=pair (a i) (b i);let n:=x.length
  have h:=pair_within (original x) (n+1) (n+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) body
  apply h.1.trans;apply congrArg₂ List.append
  · exact (h.2.1.raise (Nat.le_succ _)).copied (n+1) (by have:=h.2.1.room;omega)
  · exact (h.2.2.raise (Nat.le_succ _)).copied (n+1) (by have:=h.2.2.room;omega)

theorem Prints.append {α:Type u} {s a b:α→Word} (p:Prints s a) (q:Prints s b):Prints s (fun i=>a i++b i):=
  (p.both q).then_ (joined a b)
end Paper7.NativeDfsControl.Files
#print axioms Paper7.NativeDfsControl.Files.Prints.both
#print axioms Paper7.NativeDfsControl.Files.Prints.append
