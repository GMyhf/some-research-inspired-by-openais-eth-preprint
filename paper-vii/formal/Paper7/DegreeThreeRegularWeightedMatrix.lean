import Paper7.DegreeThreeRegularMatrix
import Paper7.DegreeThreeRegularWeights

/-! The true Boolean source and target matrices index the same
weighted Hamiltonian polynomial under the explicit exterior
substitution. The orientations and the new unit weights are
visible on the numbered matrix, before choosing any tour. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Regular
open PlaneDrawing PlaneDrawing.Numeric PlaneDrawing.RegularPlacement PermissionBridgeOrdinary
open scoped Classical BigOperators
variable {V E R:Type} [Fintype V] [CommSemiring R] {G:Graph V E} {g:GraphFile}
theorem Numbering.weighted (M:Numbering G g) (w:V→V→R):
    (∑p:GlobalParityHamiltonianHard.Supported g.edge,∏j,w (M.num.symm j) (M.num.symm (p.val j)))=
      ∑p:G.Supported,∏j,w j (p.val j):=by
  let item:=fun p:GlobalParityHamiltonianHard.Supported g.edge=>∏j,w (M.num.symm j) (M.num.symm (p.val j))
  have each (p:G.Supported):item (M.cycles p)=∏j,w j (p.val j):=by
    let f:=fun j=>w (M.num.symm j) (M.num.symm ((M.cycles p).val j))
    calc _=∏v,f (M.num v):=(M.num.prod_comp f).symm
         _=∏v,w v (p.val v):=by
           apply Finset.prod_congr rfl;intro v _
           change w (M.num.symm (M.num v)) (M.num.symm ((M.num.permCongr p.val) (M.num v)))=_
           simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  calc _=∑p:G.Supported,item (M.cycles p):=(M.cycles.sum_comp item).symm
       _=∑p:G.Supported,∏j,w j (p.val j):=Finset.sum_congr rfl (fun p _=>each p)
namespace Matrix
variable (p:Inp) (P:Located p.T) (w:Fin (old p).n→Fin (old p).n→R)
def originalWeight (u v:(W p).V):R:=w ((Numeric.crossed p.T).vertices u) ((Numeric.crossed p.T).vertices v)
def newWeight (x y:Fin (output p).n):R:=Fan.lifted (chain P) (originalWeight p w) ((number p).symm x) ((number p).symm y)
theorem actual_weighted:
    (∑q:GlobalParityHamiltonianHard.Supported (output p).edge,∏x,newWeight p P w x (q.val x))=
      ∑q:GlobalParityHamiltonianHard.Supported (old p).edge,∏x,w x (q.val x):=by
  let A:=originalWeight p w;let B:=Fan.lifted (chain P) A
  let before:Numbering (W p).G (old p):=⟨(Numeric.crossed p.T).vertices,inherited p⟩
  calc _=∑q:(Fan.graph (W p).G (pins P)).Supported,∏x,B x (q.val x):=(model p P).weighted B
       _=∑q:(W p).G.Supported,∏x,A x (q.val x):=Fan.weighted_hamiltonian (chain P) A
       _=∑q:GlobalParityHamiltonianHard.Supported (old p).edge,∏x,A (before.num.symm x) (before.num.symm (q.val x)):=(before.weighted A).symm
       _=_:=by
         apply Finset.sum_congr rfl;intro q _
         apply Finset.prod_congr rfl;intro x _
         exact congrArg₂ w (before.num.apply_symm_apply x) (before.num.apply_symm_apply (q.val x))
theorem seen (u v:(W p).V⊕Fin 1):newWeight p P w (number p u) (number p v)=Fan.lifted (chain P) (originalWeight p w) u v:=by
  simp only [newWeight,Equiv.symm_apply_apply]
theorem unit_arcs (h:originalWeight p w (pins P 1) (pins P 2)=1):
    let a:=number p (.inl (pins P 0));let b:=number p (.inl (pins P 1));let c:=number p (.inl (pins P 2));let x:=number p (.inr 0)
    newWeight p P w b c=1 ∧ newWeight p P w b x=1 ∧ newWeight p P w x c=1 ∧ newWeight p P w x a=1:=by
  dsimp only;rw [seen,seen,seen,seen];exact Fan.unit_arcs (chain P) _ h
end Matrix
end Paper7.DegreeThreeHamiltonian.Regular
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Matrix.actual_weighted
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Matrix.unit_arcs
