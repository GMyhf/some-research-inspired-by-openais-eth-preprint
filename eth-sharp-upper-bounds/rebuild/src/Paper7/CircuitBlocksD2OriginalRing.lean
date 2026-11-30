import Paper7.CircuitBlocksD2GroundCoefficients
import Paper7.CircuitBlocksD2RootLocalProgram

/-! The whole ground-ring reply of the original D1 problem is the complete
histogram consumed by the D2 postprocessor. Both use the same ordered
per-vertex port words, including the empty word. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeDfsActive NativeDfsLeaf NativeDfsLeaf.OwnerFile NativeDfsControl.Files NativeDfsNetwork.BareGraph
open MainReconstruction FinitePrecision PermissionCoordinateInput NativeIntegerMonomial NativeBinary
open scoped Polynomial BigOperators
abbrev Entry (g:Data):=Fin (g.V+g.H)→List Bool→ℤ
def value (g:Data) (f:Entry g) (i:Fin (g.V+g.H)) (σ:Fin g.E→Bool):ℤ:=
  rowEntry g.x g.y (fun j=>f (Fin.castAdd g.H j)) (fun j=>f (Fin.natAdd g.V j)) σ i
def network (g:Data) (f:Entry g):=fromPorts g.x g.y (fun j=>f (Fin.castAdd g.H j)) (fun j=>f (Fin.natAdd g.V j))
theorem integer_value (g:Data) (f:Entry g):contraction (value g f)=NativeNetwork.contraction (network g f):=by
  unfold contraction NativeNetwork.contraction
  apply Finset.sum_congr
  · ext σ;simp only [Finset.mem_univ]
  intro σ _
  exact mask_product g.x g.y _ _ σ
def problem (z:Task) (f:Entry z.g):Direct.Problem:=
  ⟨graph z,fun i bits=>coefficient (p z) z.q (f i bits)⟩
theorem actual_value (z:Task) (f:Entry z.g) (i:Fin (z.g.V+z.g.H)) (σ:Fin z.g.E→Bool):
    value z.g f i σ=f i (Query.mk (problem z f).geom σ i).ports:=
  combined_port (problem z f).geom f σ i
theorem fits_at (z:Task) (i:Fin (z.g.V+z.g.H)) (prime:z.q.Prime) (x:ℤ) (live:0<residue z.q x):exponent z.q x<ell z:=by
  have now:=exponent_bound z.q prime x live
  have nonzero:=i.isLt
  have h:=Nat.le_mul_of_pos_left (z.q-2) (show 0<z.g.V+z.g.H by omega)
  unfold ell;omega

theorem original_polynomial (z:Task) (f:Entry z.g) (prime:z.q.Prime):
    (problem z f).original=takeJet (ell z) (∑σ,∏i,localPolynomial (Word (p z)) z.q (value z.g f i σ)):=by
  let h:=problem z f
  let L:=fun i:Fin z.g.V=>h.originalEntry (Fin.castAdd z.g.H i)
  let R:=fun i:Fin z.g.H=>h.originalEntry (Fin.natAdd z.g.V i)
  change NativeNetwork.contraction (fromPorts z.g.x z.g.y L R)=_
  simp only [NativeNetwork.contraction,map_sum,map_prod]
  apply Finset.sum_congr
  · ext σ;simp only [Finset.mem_univ]
  intro σ _
  apply (mask_product z.g.x z.g.y L R σ).symm.trans
  apply Finset.prod_congr rfl;intro i _
  have at_:=combined_port h.geom h.originalEntry σ i
  change rowEntry z.g.x z.g.y L R σ i=_
  apply at_.trans
  rw [actual_value]
  exact root_input _ _ _ _ (fits_at z i prime _)

theorem whole_reply (z:Task) (f:Entry z.g) (prime:z.q.Prime):
    (problem z f).answer=Batch.littleReply (value z.g f) z.q:=by
  rw [Direct.Problem.original_answer]
  unfold words Batch.littleReply Batch.lowFile NativeMoment.blocks
  apply List.flatMap_congr;intro j mem
  have inside:j<ell z:=List.mem_range.mp mem
  let i:Fin (ell z):=⟨j,inside⟩
  change encode (p z) (readJet (ell z) i (problem z f).original)=_
  rw [original_polynomial z f prime,read_take,whole_coeff _ z.q prime (value z.g f) i,encode_cast]
  rw [NativeD2ReplyInteger.histogram,dif_pos prime,NativePrimeHorner.originalCoefficients,dif_pos (show j<1+(z.g.V+z.g.H)*(z.q-2) from inside)]
  rfl

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.integer_value
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.whole_reply
