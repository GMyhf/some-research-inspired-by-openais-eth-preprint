import Paper7.NormalBarrierSparseWalshCITapeSeedGrid

/-! For updates during decoding, evaluate the hash on all padded
frequency coordinates. The leading lane of an odd-width source can
be nonzero in a proposed intermediate model. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.HashGrid
open QuadraticVerifier QuotientRecovery BinaryBasis BinaryModulus TraceSlices Condenser TapeSeed
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open MainUniform MainUniform.Numbers

abbrev Index (t:ℕ):=Σs:Seed t,Fin (s.1.B t*s.1.v)
def src {t:ℕ} (z:Index t):=Files.pair (seedCtx z.1) (tally z.2.val)
def lanes {t:ℕ} (z:Index t):Fin (z.1.1.B t)×Fin z.1.1.v:=finProdFinEquiv.symm z.2
def blocks_ {t:ℕ} (z:Index t):Fin (z.1.1.m t)×Fin (z.1.1.degree t):=finProdFinEquiv.symm (lanes z).1
def job {t:ℕ} (z:Index t):Column_:=
  let p:=z.1.1
  ⟨p.predD t,p.g t,p.a t,word _ z.1.2,p.v,p.m t,3^outer p.v,by positivity,p.b t,(lanes z).2,(blocks_ z).1⟩
def bit_ {t:ℕ} (z:Index t):=RankReduction.Tape.bit (entry (job z).out (blocks_ z).2)

theorem physical_bit (t:ℕ):Computes (@src t) (fun z=>[bit_ z]) := by
  let S:=@src t;let p:=fun z:Index t=>z.1.1
  have input:Computes S S:=(copy S).computes
  have held:Computes S (Origin.source∘p):=input.first.first
  have ix:N S (fun z=>z.2.val):=input.second
  have v:=held.then_ (padded_.reindex p)
  have d:=held.then_ ((degree_ t).reindex p)
  have std (z:Index t):0<(p z).v:=by
    by_contra h;have n:(p z).v=0:=Nat.eq_zero_of_not_pos h
    have r:0<(p z).B t*(p z).v:=Nat.zero_lt_of_lt z.2.isLt;rw [n,Nat.mul_zero] at r;omega
  have j:N S (fun z=>(lanes z).1.val):=quot ix v std
  have i:N S (fun z=>(lanes z).2.val):=rem_ ix v std
  have block:N S (fun z=>(blocks_ z).1.val):=quot j d (fun _=>Nat.succ_pos _)
  have bit:N S (fun z=>(blocks_ z).2.val):=rem_ j d (fun _=>Nat.succ_pos _)
  have g:=held.then_ ((modulus_ t).reindex p)
  have a:=held.then_ ((noncube_ t).reindex p)
  have seed:=numbered_file S (fun z=>(p z).degree t) (fun z=>z.1.2) d input.first.second
  have column:=column_file S job g a seed (held.then_ (original_outer.reindex p)) v (held.then_ ((b_ t).reindex p)) i block
  exact FilterRank.bit_ S _ (fun z h=>RankReduction.Tape.bit (entry (job z).out h)) (fun z=>(blocks_ z).2) column bit

def mat {t:ℕ} (z:Seed t):Fin (z.1.B t)→X z.1.v:=fun j i=>bitColumn (z.1.lib t)[z.2.val] i j
theorem grid (t:ℕ) (tp:0<t):Computes (@seedCtx t) (fun z=>TapeAffine.grid (mat z)) := by
  have origin:Computes (@seedCtx t) (Origin.source∘Sigma.fst):=(copy _).computes.first
  have size:=mul (origin.then_ ((B_ t tp).reindex Sigma.fst)) (origin.then_ (padded_.reindex Sigma.fst))
  apply (collect_bits (@seedCtx t) (fun z=>z.1.B t*z.1.v) (fun z j=>bit_ (t:=t) ⟨z,j⟩) size (physical_bit t)).congr
  intro z;apply congrArg List.ofFn;funext j
  simp only [bit_,mat,Origin.lib,library_,Vector.getElem_ofFn,bitColumn,Condenser.cell,blocks]
  rfl
theorem apply_ {t:ℕ} (s:Seed t) (x:X s.1.v):
    TapeAffine.affine x (mat s) 0=maps (s.1.lib t) s.2 x := by
  funext j
  change 0+dot x (mat s j)=dot (entry (packed (fun i=>bitColumn (s.1.lib t)[s.2.val] i j))) x
  rw [zero_add];simp only [dot,entry_packed,mat];apply Finset.sum_congr rfl;intro i _;exact mul_comm ..

end Paper7.NormalBarrier.SparseWalshCI.HashGrid
#print axioms Paper7.NormalBarrier.SparseWalshCI.HashGrid.grid
#print axioms Paper7.NormalBarrier.SparseWalshCI.HashGrid.apply_

