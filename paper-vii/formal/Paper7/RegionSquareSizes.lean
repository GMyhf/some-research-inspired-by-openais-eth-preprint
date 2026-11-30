import Paper7.RegionSquareClause
/-! Size of the explicitly signed input. Unary row counts, private
occurrence identifiers, public polarities, and the entire ordinary
sparse-CSP request are charged. -/
noncomputable section
namespace Paper7.RegionHierarchy.Square
open CircuitBlocks CircuitBlocks.SparseCSP CircuitBlocks.Boundary CircuitBlocks.Boundary.Deployment
open NativeDfsControl.Files CircuitEncoding
open QuadraticVerifier.RankReduction.Physical.GateQueries CircuitLanguages CircuitLanguages.Preparation
open scoped BigOperators

def Block.mass (q:Block b):=b+q.clauses+q.I+2
def Block.sourceCap (m:ℕ):=70*(m+1)^2+10*(m+1)^3
theorem Block.shape_size (q:Block b):q.shape.partition.original.length≤70*(q.mass+1)^2:=by
  let x:=q.shape.partition;let g:=q.shape.g;let W:=Code.width b g;let m:=q.mass
  have raw:x.original.length=q.shape.b+1+(x.S+(b+g)*W):=by
    simp only [Partition.original,Emit.bare,Source.sourceFile,List.length_append,ResidueSegments.unary_length,fields_length,
      Partition.S];rfl
  have gates:x.S=g*(6+2*W)+4*W+1:=Code.size _
  have wb:W≤b+g+3:=by change (b+g+2).log2+1≤_;have:=Nat.log2_le_self (b+g+2);omega
  have bg:b+g≤m:=by dsimp only [g,m,Block.mass,Shape.g,Block.shape];omega
  have block:q.shape.b≤m:=by dsimp only [m,Block.mass,Shape.b,Block.shape];omega
  have G:g≤m+1:=by omega
  have V:b+g≤m+1:=by omega
  have W0:W≤4*(m+1):=by omega
  have A:=Nat.mul_le_mul G (show 6+2*W≤14*(m+1) by omega)
  have B:=Nat.mul_le_mul V W0
  rw [raw,gates];change _≤70*(m+1)^2
  nlinarith only [A,B,W0,block,Nat.zero_le m]

theorem Block.scope_le (q:Block b) (j:Fin q.clauses):(q.shape.scope j).length≤q.I:=by
  change ((q.shape.occurrences j).map q.name).length≤q.I
  rw [List.length_map]
  exact (List.length_filter_le ..).trans List.length_finRange.le

theorem Block.literal_size (q:Block b):q.literals.length≤10*(q.mass+1)^3:=by
  let m:=q.mass
  have rows_:q.clauses≤m:=by dsimp only [m,Block.mass];omega
  have bi:b+q.I≤m:=by dsimp only [m,Block.mass];omega
  have mask_ (j:Fin q.clauses) (s:Bool):(q.mask j s).length≤m:=by
    rw [mask_size];have:=q.scope_le j;have:=width_le b;omega
  have row_ (j:Fin q.clauses):(q.record j).length≤4*(m+1):=by
    rw [Block.record,NativeDfsLeaf.Product.pair_size];have:=mask_ j true;have:=mask_ j false;omega
  have caps:=directory_size (4*(m+1)) row_
  have books: q.clauses*((q.clauses+1)*(4*(m+1)))≤(m+1)*((m+1)*(4*(m+1))):=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  rw [Block.literals,NativeDfsLeaf.Product.pair_size]
  simp only [tally,List.length_replicate]
  change _≤10*(m+1)^3
  have q0: (directory q.record).length≤4*(m+1)^3:=(caps.trans books).trans_eq (by ring)
  have lo:m+1≤(m+1)^3:=(pow_one (m+1)).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide:1≤3))
  omega

theorem Block.source_size (q:Block b):q.source.length≤2*Block.sourceCap q.mass+1:=by
  rw [Block.source,NativeDfsLeaf.Product.pair_size]
  have:=q.shape_size;have:=q.literal_size;dsimp only [Block.sourceCap];omega

structure Sparse (s:Instance) (d k:ℕ):Prop where
  clauses:∀i,(s.block i).clauses≤d*s.b
  width_:∀i j,((s.block i).shape.scope j).length≤k

theorem Block.occurrences (q:Block b):q.I=∑j:Fin q.clauses,(q.shape.scope j).length:=by
  classical
  have row_ (j:Fin q.clauses):(q.shape.scope j).length=Finset.card (Finset.univ.filter (fun r=>q.clause r=j)):=by
    simp only [Shape.scope,List.length_map,Shape.occurrences,Block.shape]
    rw [←List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),List.toFinset_filter]
    simp
  simp_rw [row_]
  symm
  have h:=Finset.sum_card_fiberwise_eq_card_filter (s:=Finset.univ) (t:=Finset.univ) (g:=q.clause)
  simpa using h

theorem Sparse.occurs (h:Sparse s d k) (i:Fin s.b):(s.block i).I≤(d*k)*s.b:=by
  rw [Block.occurrences]
  calc (∑j:Fin (s.block i).clauses,((s.block i).shape.scope j).length)≤∑_j:Fin (s.block i).clauses,k:=
        Finset.sum_le_sum (fun j _=>h.width_ i j)
       _=(s.block i).clauses*k:=by simp
       _≤(d*s.b)*k:=Nat.mul_le_mul_right _ (h.clauses i)
       _=_:=by ring

end Paper7.RegionHierarchy.Square
#print axioms Paper7.RegionHierarchy.Square.Block.source_size
#print axioms Paper7.RegionHierarchy.Square.Sparse.occurs
