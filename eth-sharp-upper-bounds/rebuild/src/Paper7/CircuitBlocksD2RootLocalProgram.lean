import Paper7.CircuitBlocksD2OriginalGeometry
import Paper7.CircuitBlocksD2MonomialPrinter
import Paper7.NativeDfsFileCallback

/-! Surround an original signed vertex-entry evaluator with the physical parser
and the modular generator/logarithm calculations required by a D1 root call. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Leaf
open NativeDfsActive NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsNetwork.Directory.Creation

structure Job where
  z:Task
  prime:z.q.Prime
  name:Fin (z.g.V+z.g.H)
  spins:Word
  sign:Bool
  magnitude:Word

def ports (j:Job):Word:=Files.pair (CircuitEncoding.Code.field (originWidth (j.z.g.V+j.z.g.H) j.z.g.E) j.name.val) j.spins
def requested (j:Job):Word:=Files.pair (localDescriptor j.z) (ports j)
def oldRequest (j:Job):Word:=Files.pair j.z.archive (ports j)
def signed (j:Job):Word:=j.sign::j.magnitude
def saved (j:Job):Word:=Files.pair (signed j) (requested j)
def result (j:Job):Word:=tensor (p j.z) (ell j.z) 1 j.z.q (NativeJetInteger.integer j.sign j.magnitude)
theorem request:Prints requested oldRequest:=(copy requested).first.second.both (copy requested).second
theorem framed:Prints saved (fun j=>rawSource (by decide:5≤252)
    (params (p j.z) (ell j.z) 1 j.z.q j.magnitude.length) (signed j)):=by
  let header:Job→Fin 3→ℕ:=fun j=>localFields j.z
  have ns (i:Fin 3):Prints saved (fun j=>tally (header j i)):=
    (copy saved).second.first.first.then_ (tuple_field header i)
  have signed_:Prints saved signed:=(copy saved).first
  have digits:Prints saved Job.magnitude:=signed_.then_ (dropOne Job.sign Job.magnitude)
  apply Files.frame saved (by decide:5≤252) _ signed
  · intro i;fin_cases i
    · exact ns 0
    · exact ns 1
    · exact constant _ [true]
    · exact ns 2
    · exact digits.length_
  · exact signed_
theorem produced:Prints saved result:=by
  obtain ⟨D,o,F,A,e,run_,answer⟩:=source_file
  apply framed.raw run_;intro j
  have file:=answer (p j.z) (ell j.z) 1 j.z.q j.prime j.sign j.magnitude
  exact (congrArg Fields.bits file).trans (Fields.bits_word _)
theorem ordinary (D:Decider) (o:Fin D.k):
    ∃Z:Decider,∃out:Fin Z.k,∃C e:ℕ,∀j t W,
      FileCall.Returns D o (Fields.word (oldRequest j)) (Fields.word (signed j)) t W →
      let P:=C*((requested j).length+(signed j).length+1)^e
      ∃u≤P+t,FileCall.Returns Z out (Fields.word (requested j)) (Fields.word (result j)) u (P+W):=
  callback request produced D o

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Leaf
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Leaf.ordinary
