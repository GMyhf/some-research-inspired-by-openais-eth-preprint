import Paper7.BackdoorPhysicalTripleFileRows

namespace Paper7.QuadraticVerifier.BackdoorCount.TripleFile
open Explicit Combined NativeBinary CircuitLanguages CircuitLanguages.Preparation CountCompiler.GateCNF NativePhysicalSlots.Stream
open CircuitBlocks.Boundary CircuitBlocks.Boundary.Source WordSimulation.MultiTape CounterCode.Stmt.Emitter Public

def readEntry (xs:List Bool):Option ((ℕ×ℕ×ℕ)×List Bool):=do
  let (a,s)←CircuitEncoding.Code.readUnary xs;let (b,t)←CircuitEncoding.Code.readUnary s;let (c,u)←CircuitEncoding.Code.readUnary t;return ((a,b,c),u)
theorem read_entry (q:Record n) (tail_:List Bool):readEntry (encoding q++tail_)=some ((q.1.val,q.2.1.val,q.2.2.val),tail_):=by simp [readEntry,encoding,List.append_assoc,Fields.read_unary]

theorem row_encoding (U:Support n):(entries U).flatMap encoding=rowWords U:=by
  simp only [entries,rowWords,List.flatMap_assoc];apply List.flatMap_congr;intro i _
  by_cases a:i∈U
  · rw [if_pos a,secondWords];apply List.flatMap_congr;intro j _
    by_cases b:i<j ∧ j∈U
    · rw [if_pos b,thirdWords];apply List.flatMap_congr;intro k _
      by_cases h:j<k ∧ k∈U
      · simp [Usable,a,b.1,b.2,h.1,h.2]
      · by_cases first:j<k
        · have outside:k∉U:=fun z=>h ⟨first,z⟩;simp [Usable,outside]
        · simp [Usable,first]
    · by_cases lt:i<j
      · have outside:j∉U:=fun z=>b ⟨lt,z⟩;simp [Usable,outside]
      · simp [Usable,lt]
  · simp [Usable,a]

def printPlan (N R S:Term k):Plan k:=
  let start:=N.plus (S.times R)
  times S (rows_ N.up (start.up.plus (index.times N.up)))

theorem printed (L:BackdoorCount.Input n r) (A:Support n) (N R S:Term k) (v:Fin k→ℕ) (hn:N.eval v=n) (hr:R.eval v=r) (hs:S.eval v=(occurrences L).length):
    let H:=(capacity N R S).eval v;let m:=memory (Explicit.Original.payload L A)
    text_ H m H (printPlan N R S) v=(all L).flatMap encoding:=by
  let s:=(occurrences L).length;let hi:=(capacity N R S).eval v;let raw:=Explicit.Original.payload L A;let m:=memory raw
  let loc:=n+s*r;let t:=N.plus (S.times R);let u:=Explicit.Original.matrix s r (Explicit.Original.owner L);let ids:=Explicit.Original.allowed A
  let mat:=Explicit.Original.matrix s n (Explicit.Data.incidence L)
  have base:t.eval v=loc:=by change N.eval v+(S.times R).eval v=_;rw [Term.times_value,hn,hr,hs]
  have masks:ids.length=n:=List.length_ofFn;have rows:u.length=s*r:=Explicit.Original.matrix_length ..
  have inc:Segment raw loc mat:=⟨ids++u,[],by simp only [raw,Explicit.Original.payload,ids,u,mat,s,List.append_nil,List.append_assoc],by rw [List.length_append,masks,rows]⟩
  have board:=Explicit.Original.board raw loc s n (Explicit.Data.incidence L) inc
  have bound:loc+s*n≤raw.length:=by rw [show raw.length=n+(s*r+s*n) from Explicit.Original.payload_length L A];dsimp only [loc];omega
  have size:hi=raw.length+1+n+(n+1)+(r+s)+1:=(geometry L A N R S v hn hr hs).2.2.2
  let f:=fun j:Fin s=>rowWords ((occurrences L).get j).2
  have go:text_ hi m hi (printPlan N R S) v=(List.finRange s).flatMap f:=by
    apply loop _ _ _ _ _ _ _ hs (by omega);intro j
    let y:=extend v j.val;let a:=t.up.plus (index.times N.up)
    have at_:a.eval y=loc+j.val*n:=by
      change t.up.eval y+(index.times N.up).eval y=_;rw [Term.times_value,show t.up.eval y=t.eval v from Term.lifted ..,base,show N.up.eval y=N.eval v from Term.lifted ..,hn,show index.eval y=j.val from index_value ..]
    let U:=((occurrences L).get j).2
    have data_:Row m (a.eval y) hi U:=by
      rw [at_];constructor
      · have within:(j.val+1)*n≤s*n:=Nat.mul_le_mul_right n (Nat.succ_le_of_lt j.isLt)
        rw [Nat.succ_mul] at within
        have w:loc+j.val*n+n≤loc+s*n:=by omega
        exact w.trans (bound.trans (by omega))
      · intro i;exact (board j.val j.isLt i.val i.isLt).trans (Explicit.Data.at_ L j i)
    exact row_ N.up a y m hi hi U ((Term.lifted ..).trans hn) data_ (by omega)
  change text_ hi m hi (printPlan N R S) v=(all L).flatMap encoding
  rw [go];have rest:((occurrences L).map (fun q=>q.2)).flatMap rowWords=(all L).flatMap encoding:=by
    simp only [all,List.flatMap_assoc,List.flatMap_map,row_encoding]
  rw [←rest,List.flatMap_map]
  have eq:((List.finRange s).map (fun j=>(occurrences L).get j))=occurrences L:=by rw [←List.ofFn_eq_map,List.ofFn_get]
  conv_rhs=>rw [←eq,List.flatMap_map]

theorem original_graph:∃D:ReductionLanguages.Decider,∃o:Fin D.k,∃f:ReductionLanguages.Input→ReductionLanguages.Input,∃C e:ℕ,
    PrintsWithin D o f (fun N=>C*(N+1)^e) ∧ ∀{n r:ℕ} (L:BackdoorCount.Input n r) (A:Support n) (b:ℕ),
      f (Explicit.Original.input L A b)=Fields.word ((all L).flatMap encoding):=by
  let N:Term 4:=.var 0;let R:Term 4:=.var 1;let S:Term 4:=.var 2
  obtain ⟨D,o,f,C,e,clock,run_⟩:=physical (by decide:4≤252) .empty (printPlan N R S) (capacity N R S) (capacity N R S)
  refine ⟨D,o,f,C,e,clock,?_⟩;intro n r L A b
  let v:=Explicit.Original.values n r (occurrences L).length (min b n)
  have h:=run_ v (Explicit.Original.payload L A) (Nat.zero_lt_succ _)
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (h.trans (printed L A N R S v rfl rfl rfl)))

end Paper7.QuadraticVerifier.BackdoorCount.TripleFile
#print axioms Paper7.QuadraticVerifier.BackdoorCount.TripleFile.original_graph

