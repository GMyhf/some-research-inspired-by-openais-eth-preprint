import Paper7.GraphExactThreeEdgeOrder
import Paper7.PermissionOrderedCloneDegrees

/-! Numeric graph formulas and weighted roots are generated from adjacency
alone. Prefix ranks and chronological path closure handle unused variables. -/
namespace Paper7.GraphExactThree.Graph
open PermanentEncoding GraphEdgeLists DefinitionalCNF PermissionDiagonalOrder
open PermissionOrderedClonePaths PermissionOrderedCloneFormula
open scoped BigOperators Classical
variable {N : ℕ} (G:Fin N→Fin N→Bool) (root:Fin N) (k:ℕ)

def names:ℕ:=count G root k+(count G root k+total (numeric G root k))
def clauses:CNF (Fin (names G root k)):=PermissionOrderedCloneFormula.formula (numeric G root k)
def weightRoot (e:Edge G):Fin (names G root k):=order _ _ (root_ (name G root k (.inl (.inl e))))

def file:=PublicFile.encode (Equiv.refl _) (clauses G root k)
theorem file_parse:
    BitStream.finiteFile.parse (file G root k)=some (PublicFile.instanceOf (Equiv.refl _) (clauses G root k),[]):=
  PublicFile.parse _ _
theorem width:∀c∈clauses G root k,c.length≤3:=width_ _ (numeric_width G root k)
theorem occurs (u:Fin (names G root k)):CNFCloning.occurrences (clauses G root k) u≤3:=
  (PermissionOrderedCloneDegrees.named_degree _ u).2

theorem weighted {R:Type*} [CommSemiring R] (hk:N≤2^k) (X:Fin N×Fin N→R):
    (∑y:{y:Fin (names G root k)→Bool // Holds (clauses G root k) y},
      ∏e:Edge G,if y.val (weightRoot G root k e) then X e.val else 1)=HamiltonianPolynomial.polynomial G X:=by
  let B:=base G root k
  let ev:=((numericModels (numeric G root k)).trans (CNFRenumber.models B (name G root k)).symm).trans
    (CNFCloning.solutionEquiv B).symm
  let w:=fun x:{x:CNFCloning.Clone B→Bool // Holds (CNFCloning.encode B) x}=>
    ∏e:Edge G,if x.val (CNFCloning.root B (.inl (.inl e))) then X e.val else 1
  apply Eq.trans (Equiv.sum_comp ev w)
  exact (LinearHamiltonian.weighted_cycles (src G) (dst G) (out G) (incoming G) root (all G)
    (mem_all G) (mem_out G) (mem_incoming G) hk (fun e b=>if b then X e.val else 1)).trans
    (HamiltonianPolynomial.cycle_sum G X)

theorem measures:
    let S:=1000*(N+1)^2*(k+1)
    names G root k≤2*S ∧ (clauses G root k).length≤2*S:=by
  let B:=base G root k
  have old:=LinearHamiltonian.graph_size (k:=k) G root
  change Fintype.card (CNFCloning.Clone B)≤_ ∧ (CNFCloning.encode B).length≤_ at old
  rw [CNFCloning.clone_card,CNFCloning.encode_size] at old
  have eq : Fintype.card (raw G root k)=count G root k:=(Fintype.card_congr (name G root k)).trans (Fintype.card_fin _)
  have same:total (numeric G root k)=total B:=by simp [total,numeric,rename,B,Function.comp_def]
  have len:(numeric G root k).length=B.length:=CNFRenumber.clauses B _
  change Fintype.card (raw G root k)+total B≤_ ∧ B.length+Fintype.card (raw G root k)+total B≤_ at old
  rw [eq] at old
  change _ ∧ (PermissionOrderedCloneFormula.formula _).length≤_
  rw [count_rows,len,names,same]
  omega

theorem complete_measures (h:0<N):
    let r:Fin N:=⟨0,h⟩
    let M:=names (@full N) r (Nat.clog 2 N)+(clauses (@full N) r (Nat.clog 2 N)).length
    N≤M ∧ M≤4000*(N+1)^2*(Nat.clog 2 N+1):=by
  let r:Fin N:=⟨0,h⟩
  obtain ⟨v,b⟩:=measures (@full N) r (Nat.clog 2 N)
  have lower:N≤(all (@full N)).length:=by rw [full_count];nlinarith
  constructor
  · change N≤(count (@full N) r _+(_+_))+_
    unfold count
    omega
  · dsimp only;linarith

end Paper7.GraphExactThree.Graph
#print axioms Paper7.GraphExactThree.Graph.weighted
#print axioms Paper7.GraphExactThree.Graph.complete_measures
