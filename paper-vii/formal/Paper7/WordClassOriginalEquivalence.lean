import Paper7.WordClassCountOutputs
import Paper7.WordClassIndexCircuit

namespace Paper7.WordClass.Advice
open NativeValueOracle ReductionLanguages Physical

/-- The raw formula is the actual native input. One program, execution
clock and set of constant/cache bytes is shared by each input length. -/
def OutputWords {α:Type} (s:α→W) (q:ℕ→ℕ) (f:(a:α)→Fin (q (s a).length)→Bool):Prop:=
  ∃d:ℕ→ProgramFile,∃T:ℕ→ℕ,∃shape:∀n,(d n).outputs.length=q n,
    PolyBound (fun n=>n+q n+bytes (d n)+T n) ∧
      ∀a (i:Fin (q (s a).length)),result (d (s a).length) (s a).get (T (s a).length) (i.cast (shape _).symm)=f a i

theorem words_circuits {s:α→W} {q:ℕ→ℕ} (f:(a:α)→Fin (q (s a).length)→Bool):
    OutputWords s q f ↔ OutputCircuits s q f:=by
  constructor
  · rintro ⟨d,T,shape,size,correct⟩
    let ext:FunctionFamily q:=fun n x i=>result (d n) x (T n) (i.cast (shape n).symm)
    have src:WordClass.words q (fun _ _=>True) ext:=⟨d,T,shape,size,fun _ _ _ _=>rfl⟩
    obtain ⟨c,bound,ok⟩:=forward_family src
    exact ⟨c,bound,fun a=>(ok _ _ trivial).trans (funext (correct a))⟩
  · rintro ⟨c,bound,correct⟩
    let ext:FunctionFamily q:=fun n x=>(c n).run x
    have src:WordClass.circuits q (fun _ _=>True) ext:=⟨c,bound,fun _ _ _=>rfl⟩
    obtain ⟨d,T,shape,size,ok⟩:=reverse_family src
    exact ⟨d,T,shape,size,fun a i=>(ok _ _ trivial i).trans (congrFun (correct a) i)⟩

theorem original_count_equivalence :
    (OutputWords CNFRoot.source countWidth countBits ↔ OutputCircuits CNFRoot.source countWidth countBits) ∧
    (OutputCircuits CNFRoot.source countWidth countBits ↔ IndexedCircuits CNFRoot.source countWidth countBits) ∧
    (IndexedCircuits CNFRoot.source countWidth countBits ↔ counts_in_FPadvice):=by
  have size:PolyBound countWidth:=PolyBound.identity.add (PolyBound.constant 1)
  have ix:=index_equivalence size countBits
  exact ⟨words_circuits countBits,ix,ix.symm.trans ordinary_output⟩

theorem ordinary_lower_bound (hard:¬OutputWords CNFRoot.source countWidth countBits):
    ¬OutputCircuits CNFRoot.source countWidth countBits ∧ ¬counts_in_FPadvice:=by
  have h:¬OutputCircuits CNFRoot.source countWidth countBits:=fun h=>hard ((words_circuits _).mpr h)
  exact ⟨h,fun h'=>h (ordinary_output.mpr h')⟩

end Paper7.WordClass.Advice
#print axioms Paper7.WordClass.Advice.original_count_equivalence
#print axioms Paper7.WordClass.Advice.ordinary_lower_bound
