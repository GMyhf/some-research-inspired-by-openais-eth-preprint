import Paper7.FinitePrecisionPublicFile
import Paper7.FinitePrecisionIndexedPrograms
import Paper7.LinearHamiltonian
import Paper7.HamiltonianPolynomial

/-! The original adjacency-list compiler, true cloned Hamiltonian CNF,
and independent edge weights under their indexed, parseable output. -/

namespace Paper7.SerializedHamiltonian

open BitStream IndexedCNF DefinitionalCNF SharedCircuit TruthComposition HamiltonianVerifier
open scoped BigOperators Classical
variable {E:Type} [DecidableEq E] {N k m:ℕ}

def names (e:E≃Fin m) : Input E N k≃Fin (m+N*k) :=
  (e.sumCongr finProdFinEquiv).trans finSumFinEquiv

variable (src dst:E→Fin N) (out incoming:Fin N→List E) (root:Fin N) (edges:List E)

def price (k:ℕ) :=5*(∑v,(out v).length)+5*(∑v,(incoming v).length)+6*N+4*k+5+edges.length*(6*k+5)

theorem cost_mono {r s w:ℕ} (h:r≤s) : circuitBound r w≤circuitBound s w := by
  unfold circuitBound
  gcongr <;> apply width_mono <;> omega

def graph (e:E≃Fin m) (k:ℕ) := (BitStream.circuit ((address (m+N*k)).via (names e))).bits
  (LinearHamiltonian.compile (k:=k) src dst out incoming root edges)

theorem graph_file (e:E≃Fin m) (k:ℕ) :
    let a:=(address (m+N*k)).via (names e)
    (BitStream.circuit a).parse (graph src dst out incoming root edges e k)=
      some (LinearHamiltonian.compile src dst out incoming root edges,[]) ∧
    (graph src dst out incoming root edges e k).length≤circuitBound (price out incoming edges k) (addressWidth (m+N*k)) := by
  let a:=(address (m+N*k)).via (names e)
  let t:=LinearHamiltonian.compile (k:=k) src dst out incoming root edges
  exact ⟨circuit_round_trip _ _,((BitStream.circuit a).bit_length t).le.trans
    ((circuit_bound a _ (fun _=>le_rfl) t).trans
      (cost_mono (LinearHamiltonian.compile_length src dst out incoming root edges)))⟩

variable [Fintype E]

noncomputable def cloned (k:ℕ) (e:LinearHamiltonian.Variables src dst out incoming root edges k≃Fin m) :=
  PublicFile.encode e (LinearHamiltonian.formula src dst out incoming root edges k)

theorem cloned_width (k:ℕ) :
    ∀c∈LinearHamiltonian.formula src dst out incoming root edges k,c.length≤3 :=
  CNFCloning.encode_width _ (TruthCNF.output_size _ _).2

theorem cloned_file (k:ℕ) (e:LinearHamiltonian.Variables src dst out incoming root edges k≃Fin m)
    (hE:∀i,i∈edges) (hout:∀v i,i∈out v↔src i=v) (hin:∀v i,i∈incoming v↔dst i=v)
    (hk:N≤2^k) {R:Type*} [CommSemiring R] (U:E→Bool→R) :
    let F:=LinearHamiltonian.formula src dst out incoming root edges k
    let z:=PublicFile.instanceOf e F
    finiteFile.parse (cloned src dst out incoming root edges k e)=some (z,[]) ∧
    (cloned src dst out incoming root edges k e).length≤2*addressWidth (m+1)+2+(3*addressWidth m+8)*F.length ∧
    (∑y:{y:Fin m→Bool // Holds z.2 y},∏i,U i (y.val (e (LinearHamiltonian.edgeRoot src dst out incoming root edges k i))))=
      ∑x:HamiltonianWitness.CycleSet src dst,∏i,U i (x.val.val i) := by
  let F:=LinearHamiltonian.formula src dst out incoming root edges k
  refine ⟨PublicFile.parse _ _,PublicFile.correct_size e F (cloned_width src dst out incoming root edges k),?_⟩
  apply Eq.trans _ (LinearHamiltonian.weighted_cycles src dst out incoming root edges hE hout hin hk U)
  exact Fintype.sum_equiv (CNFRenumber.models F e).symm _ _ (fun _=>rfl)

set_option maxHeartbeats 1900000 in
theorem complete_price (G:Fin N→Fin N→Bool) (k:ℕ) (e:LinearHamiltonian.Variables
    (PermanentEncoding.src G) (PermanentEncoding.dst G) (GraphEdgeLists.out G) (GraphEdgeLists.incoming G)
      root (GraphEdgeLists.all G) k≃Fin m) :
    let S:=1000*(N+1)^2*(k+1)
    (cloned (PermanentEncoding.src G) (PermanentEncoding.dst G) (GraphEdgeLists.out G) (GraphEdgeLists.incoming G)
      root (GraphEdgeLists.all G) k e).length≤2*addressWidth (S+1)+2+(3*addressWidth S+8)*S := by
  have hc:=LinearHamiltonian.graph_size (k:=k) G root
  have he:=Fintype.card_congr e
  rw [Fintype.card_fin] at he
  have hu:=he.symm.le.trans hc.1
  apply (PublicFile.correct_size e _ (cloned_width _ _ _ _ _ _ _)).trans
  dsimp only
  gcongr
  · exact width_mono (Nat.add_le_add_right hu 1)
  · exact width_mono hu
  · exact hc.2

#print axioms graph_file
#print axioms cloned_file
#print axioms complete_price

end Paper7.SerializedHamiltonian
