import Paper7.NativeDfsRootedStorage
import Paper7.NativeDfsOriginalDomain
/-! Charge the seven-field file to the number of edges, the jet length
and the actual local declarations (one position for each tensor, with
all bits of their shared descriptor). Isolated scalars are included. -/
namespace Paper7.NativeDfsActive.History
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork NativeDfsLeaf Storage
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def declarationSize (g:OriginalGraph):=g.V+g.H+g.descriptor.length
def manuscriptSize (g:OriginalGraph):=g.E+g.ell+declarationSize g

theorem input_polynomial (c:ℕ):∃A e:ℕ,∀g:OriginalGraph,g.s=g.E→g.delta≤g.E→g.p≤c*(g.E+1)→
    g.source.length≤A*(manuscriptSize g+1)^e:=by
  let fee:=fun (N:ℕ)=>2*(7*(2*((c+1)*(N+1))+1))+(2*(N*(N+2))+N+1)+1
  have poly_:PolyBound fee:=by
    dsimp only [fee]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul
  obtain ⟨A,e,charge⟩:=poly_;refine ⟨A,e,?_⟩;intro g scale deg prec
  let N:=manuscriptSize g;let U:=(c+1)*(N+1)
  have n_:N=g.E+g.ell+(g.V+g.H+g.descriptor.length):=rfl
  have low:N≤U:=by unfold U;rw [Nat.add_mul,Nat.one_mul];omega
  have origin:g.p≤U:=prec.trans (Nat.mul_le_mul (Nat.le_succ c) (by omega))
  have heads:(tuple g.fields).length≤7*(2*U+1):=by
    apply tuple_cap;intro i;fin_cases i
    · change g.E≤U;omega
    · change g.V≤U;omega
    · change g.H≤U;omega
    · change g.s≤U;omega
    · change g.delta≤U;omega
    · exact origin
    · change g.ell≤U;omega
  have edges:g.graph.raw.length≤N*(N+2):=by
    change (NativeGraphTrial.rawEdges g.x g.y g.Y g.X).length≤_
    rw [NativeGraphTrial.raw_size]
    have vl:=Nat.size_le.mpr (Nat.lt_two_pow_self (n:=g.V));have hl:=Nat.size_le.mpr (Nat.lt_two_pow_self (n:=g.H))
    exact Nat.mul_le_mul (by omega) (by omega)
  apply le_trans _ (charge N)
  unfold OriginalGraph.source;rw [Product.pair_size,Product.pair_size]
  change _≤2*(7*(2*U+1))+(2*(N*(N+2))+N+1)+1;omega

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.input_polynomial
