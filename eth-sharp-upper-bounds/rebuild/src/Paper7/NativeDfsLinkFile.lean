import Paper7.NativeDfsLinkParser
import Paper7.CircuitBlocksBoundaryPlainPlan
import Paper7.NativeDfsNamedGeometry

/-! All dimensions of the continuation come from the measured source.
The list of links, both frame coordinates and the previous directory
are read as bytes from the single standard input. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Directory.Creation.Assemble
open NativeDfsControl.Parts NativeBinary NativePhysicalSlots.File NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat
open NativeGraphTable PermissionExposedPublicPowers CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages

def count:Term 1:=.var 0
def limit:Term 1:=(count.plus count).plus (.constant 3)
def source:Span 1:=⟨.constant 0,count⟩
def firstPlan:Plan 1:=tagged source (first source).copy_

theorem size_bounds (I:Instance) (q:List Bool):
    I.B≤(I.file q).length ∧ I.depth≤(I.file q).length ∧ I.W≤(I.file q).length:=by
  simp only [Instance.file,Instance.answer,Instance.caller,Instance.metadata,Counter.Tagged.pairWord,
    List.length_append,ResidueSegments.unary_length];omega

theorem result (I:Instance) (valid:I.Valid) (q:List Bool):
    let xs:=I.file q;let v:=fun _:Fin 1=>xs.length;let m:=rows 0 (memory xs) ((family count limit).rows v)
    text_ (limit.eval v) m ((top count limit).eval v) (decode count limit source) v=I.result:=by
  let xs:=I.file q;let n:=xs.length;let v:=fun _:Fin 1=>n;let m:=rows 0 (memory xs) ((family count limit).rows v)
  let U:=limit.eval v;let C:=(top count limit).eval v
  have n_:count.eval v=n:=rfl
  have cap:n<C:=by
    change n<count.eval v+((PermissionExposedPublicPowers.inc limit).times (PermissionExposedPublicPowers.inc limit)).eval v
    rw [Term.times_value,n_];change n<n+(U+1)*(U+1)
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
  obtain ⟨powers,keep⟩:=power_grid count limit v (memory xs)
  have h:Has source v m n xs:=by
    refine ⟨rfl,?_,?_⟩
    · change 0+xs.length≤xs.length;omega
    · change view m 0 xs.length=xs
      exact (below_view (memory xs) m n 0 xs.length keep (by dsimp only [n];omega)).trans (memory_view xs)
  have u:U=n+n+3:=rfl
  have small:I.B≤n ∧ I.depth≤n ∧ I.W≤n:=size_bounds I q
  have w:Work I count limit v m n C:=⟨cap,by change n<U;omega,powers,by change 2*I.B≤U ∧ I.depth≤U ∧ I.W≤U;omega⟩
  exact decoded_file I valid q count limit source v m n C w h

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^e) ∧
    ∀(I:Instance),I.Valid→∀q,f (Fields.word (I.file q))=Fields.word I.result:=by
  obtain ⟨D,o,f,A,e,clk,out⟩:=CircuitBlocks.Boundary.Emit.plain_plan (family count limit) (decode count limit source)
    limit (top count limit)
  refine ⟨D,o,f,A,e,clk,?_⟩;intro I valid q
  have computed:=out (Fields.word (I.file q)) (show 0<(I.file q).length+(I.file q).length+3 by omega)
  simp only [Fields.bits_word] at computed
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (computed.trans (result I valid q)))

theorem project:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^e) ∧
    ∀q ys,f (Fields.word (Counter.Tagged.pairWord q ys))=Fields.word q:=by
  let bound:Term 1:=count.plus (.constant 1)
  obtain ⟨D,o,f,A,e,clk,out⟩:=CircuitBlocks.Boundary.Emit.plain_plan .empty firstPlan bound bound
  refine ⟨D,o,f,A,e,clk,?_⟩;intro q ys
  let x:=Counter.Tagged.pairWord q ys;let m:=memory x;let v:=fun _:Fin 1=>x.length;let n:=x.length
  have original:Has source v m n x:=⟨rfl,by change 0+x.length≤x.length;omega,memory_view x⟩
  have h:=pair_within original (n+1) (n+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) (first source).copy_
  have out_:=out (Fields.word x) (Nat.zero_lt_succ _)
  simp only [Fields.bits_word,Family.rows,rows] at out_
  have eq:text_ (n+1) m (n+1) firstPlan v=q:=h.1.trans ((h.2.1.raise (Nat.le_succ _)).copied (n+1) (by have:=h.2.1.room;omega))
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (out_.trans eq))

end Paper7.NativeDfsNetwork.Directory.Creation.Assemble
#print axioms Paper7.NativeDfsNetwork.Directory.Creation.Assemble.ordinary
#print axioms Paper7.NativeDfsNetwork.Directory.Creation.Assemble.project
