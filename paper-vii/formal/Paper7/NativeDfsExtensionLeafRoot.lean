import Paper7.NativeDfsExtensionLeafBare
import Paper7.NativeDfsLeafMaskSum
import Paper7.NativeDfsLeafOwnerFile
/-! The leaf machine contracts the original incidence tables. The
sole local call is on the archive, the actual stored creation pair,
and the original ordered incident assignments; the caller does not
supply an ordinal-dependent response sequence to the computation. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Leaf.Bare
open NativeDfsControl NativeDfsControl.Files
open NativeDfsLeaf (rowEntry fromPorts all_masks)
open NativeDfsLeaf.OwnerFile
open CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages
open scoped BigOperators

def graphSource (g:Geometry) (s:Use):Problem:=⟨g.file,s,g.V+g.H,g.E⟩
def row (g:Geometry) {s:Use} (l:Fin g.V→List Bool→Cell s) (r:Fin g.H→List Bool→Cell s)
    (h j:ℕ):Cell s:=
  if hj:j<g.V+g.H then rowEntry g.x g.y l r (CircuitBlocks.Boundary.BlockEntry.digits g.E h) ⟨j,hj⟩ else 0

theorem contraction (g:Geometry) {s:Use} (l:Fin g.V→List Bool→Cell s) (r:Fin g.H→List Bool→Cell s):
    (∑h∈Finset.range (2^g.E),Product.total 1 (row g l r h) (g.V+g.H))=NativeNetwork.contraction (fromPorts g.x g.y l r):=by
  rw [←all_masks g.x g.y l r]
  apply Finset.sum_congr rfl;intro h _
  rw [Product.total_eq,one_mul,←Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl;intro j _
  exact dif_pos j.isLt

theorem original (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,
    ∀(g:Geometry) (s:Use) (l:Fin g.V→List Bool→Cell s) (r:Fin g.H→List Bool→Cell s) (T W:ℕ),
    (∀(σ:Fin g.E→Bool) (j:Fin (g.V+g.H)),∃u≤T,FileCall.Returns D d (Fields.word (Query.word ⟨g,σ,j⟩))
      (Fields.word (block s (rowEntry g.x g.y l r σ j))) u W)→
    let src:=graphSource g s;let P:=C*(src.source.length+1)^e
    ∃u≤(2^g.E+1)*(P+784*(g.V+g.H+1)*T), FileCall.Returns Z o (Fields.word src.source)
      (Fields.word (block s (NativeNetwork.contraction (fromPorts g.x g.y l r)))) u (P+256*W):=by
  obtain ⟨J,q,A,a,owner⟩:=forward NativeDfsLeaf.OwnerFile.request D d
  obtain ⟨Z,o,B,b,complete⟩:=run J q
  have poly_:PolyBound (fun n=>B*(n+1)^b+1050*(n+1)*(A*(7*(n+1))^a+1)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,poly⟩:=poly_;refine ⟨Z,o,C,e,?_⟩;intro g s l r T W entries
  let src:=graphSource g s;let n:=src.source.length;let N:=g.V+g.H
  let H:=A*(7*(n+1))^a;let cost:=B*(n+1)^b;let P:=C*(n+1)^e
  have size_:g.file.length+(head s).length+N+g.E≤n:=source_extent src
  have pay:cost+1050*(n+1)*(H+1)≤P:=poly n
  let at_:=row g l r
  have local_ (h:ℕ) (_:h<2^g.E) (j:ℕ) (hj:j<N):∃u≤H+1+T,FileCall.Returns J q (Fields.word (pair (pair g.file (NativeDfsLeaf.MaskFile.mask g.E h)) (tally j)))
      (Fields.word (block s (at_ h j))) u (H+W):=by
    let σ:=CircuitBlocks.Boundary.BlockEntry.digits g.E h;let i:Fin (g.V+g.H):=⟨j,hj⟩
    let Q:Query:=⟨g,σ,i⟩
    have bits:List.ofFn σ=NativeDfsLeaf.MaskFile.mask g.E h:=NativeBinary.low_digits .. |>.symm
    have file:Q.source=pair (pair g.file (NativeDfsLeaf.MaskFile.mask g.E h)) (tally j):=by unfold Query.source;rw [show List.ofFn Q.σ=NativeDfsLeaf.MaskFile.mask g.E h from bits]
    have size:Q.source.length+1≤7*(n+1):=by
      rw [file];simp only [Product.pair_size,NativeDfsLeaf.MaskFile.size,tally,List.length_replicate];omega
    have small:A*(Q.source.length+1)^a≤H:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _)
    obtain ⟨t,ht,used⟩:=entries σ i
    have val_:at_ h j=rowEntry g.x g.y l r σ i:=dif_pos hj
    obtain ⟨u,hu,edge⟩:=owner Q _ t W used
    have saved:=space_mono edge (show max (A*(Q.source.length+1)^a) W≤H+W by omega)
    rw [file] at saved
    exact ⟨u,by omega,val_.symm ▸ saved⟩
  obtain ⟨u,hu,ended⟩:=complete src at_ (H+1+T) (H+W) local_
  have large:H+1≤(n+1)*(H+1):=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  have nn:N≤n:=by omega
  have mult:(N+1)*(H+1)≤(n+1)*(H+1):=Nat.mul_le_mul_right _ (Nat.add_le_add_right nn 1)
  have time_:cost+784*(N+1)*(H+1+T)≤P+784*(N+1)*T:=by
    rw [Nat.mul_add,Nat.mul_assoc 784 (N+1) (H+1)];rw [Nat.mul_assoc 1050] at pay;omega
  have eq:(∑h∈Finset.range (2^src.E),Product.total 1 (at_ h) src.N)=NativeNetwork.contraction (fromPorts g.x g.y l r):=contraction g l r
  rw [eq] at ended
  change ∃u≤(2^g.E+1)*(P+784*(N+1)*T),FileCall.Returns Z o _ _ u (P+256*W)
  exact ⟨u,hu.trans (Nat.mul_le_mul_left _ time_),space_mono ended (by
    change cost+256*(H+W)≤P+256*W;rw [Nat.mul_assoc 1050] at pay;omega)⟩
end Paper7.NativeDfsExtension.Leaf.Bare
#print axioms Paper7.NativeDfsExtension.Leaf.Bare.original
