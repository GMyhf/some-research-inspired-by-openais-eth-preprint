import Paper7.RegionSquareSizes
import Paper7.RegionSquareRate
/-! One fixed ordinary sparse-CSP machine actually calls the signed-clause
reader under the complete public assignment, contracts this original block,
and returns the full centered integer count. -/
noncomputable section
namespace Paper7.RegionHierarchy.Square
open CircuitBlocks CircuitBlocks.SparseCSP NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def limit (m:ℕ):=20*(Block.sourceCap m+m+1)

theorem Block.calls (q:Block b) (y:Fin (publicWidth b)→Bool):
    (q.problem y).size≤limit q.mass ∧
    ∀(j:Fin q.clauses) (xs:Word),xs.length=(q.shape.scope j).length→
      ((q.problem y).call j xs).length≤limit q.mass:=by
  let m:=q.mass
  have small:b+q.clauses+q.I≤m:=by dsimp only [m,Block.mass];omega
  have t:=width_le b;have lit:=q.literal_size;have sh:=q.shape_size
  have pair0:(q.problem y).archive.length=2*q.literals.length+publicWidth b+1:=by
    change (pair q.literals (List.ofFn y)).length=_;rw [NativeDfsLeaf.Product.pair_size,List.length_ofFn]
  have ar:q.literals.length≤Block.sourceCap m:=by dsimp only [m,Block.sourceCap];omega
  have geom:q.shape.partition.original.length≤Block.sourceCap m:=by dsimp only [m,Block.sourceCap];omega
  constructor
  · change (pair q.shape.partition.original (q.problem y).archive).length+b≤_
    rw [NativeDfsLeaf.Product.pair_size,pair0];change _≤20*(Block.sourceCap m+m+1);omega
  · intro j xs len
    rw [Problem.call,NativeDfsLeaf.Product.pair_size,NativeDfsLeaf.Product.pair_size,pair0]
    have h:xs.length≤q.I:=len.le.trans (q.scope_le _)
    simp only [tally,List.length_replicate]
    change _≤20*(Block.sourceCap m+m+1);have:=j.isLt;omega

theorem block_machine (d k:ℕ):∃Z:Decider,∃o:Fin Z.k,∃A e:ℕ,∃C:ℝ,0≤C ∧
    ∀(s:Instance) (i:Fin s.b) (y:s.Shared),2≤s.b→Sparse s d k→
    let q:=s.block i;let p:=q.problem y;let P:=A*(s.b+1)^e
    ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(2:ℝ)^(C*exponent (width s.b)) ∧
      FileCall.Returns Z o (Fields.word p.source) (Fields.word p.output) t P:=by
  obtain ⟨L,l,H,h,test_⟩:=literal_file.returns
  obtain ⟨Z,o,B,b,c,K,K0,process⟩:=SparseCSP.original L l (d*k:ℕ) (Nat.cast_nonneg _)
  let m:=fun n:ℕ=>n+d*n+(d*k)*n+2
  let size:=fun n:ℕ=>limit (m n)
  let local_:=fun n:ℕ=>H*(size n+1)^h
  let pre:=fun n:ℕ=>B*(size n+1)^b
  have poly:PolyBound (fun n=>pre n*(1+local_ n)+c*local_ n):=by
    dsimp only [pre,local_,size,limit,Block.sourceCap,m]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly
  let factor:ℝ:=3*max 1 (k:ℝ)
  have K1:0≤factor:=by dsimp only [factor];positivity
  refine ⟨Z,o,A,e,K*factor,mul_nonneg K0 K1,?_⟩
  intro s i y large sparse
  let q:=s.block i;let p:=q.problem y
  let R:=local_ s.b;let Q:=pre s.b;let P:=A*(s.b+1)^e;let M:=m s.b
  have hq:q.mass≤M:=by have:=sparse.clauses i;have:=sparse.occurs i;dsimp only [q,Block.mass,M,m];omega
  have mono:limit q.mass≤size s.b:=by
    dsimp only [limit,Block.sourceCap,size]
    gcongr
  obtain ⟨full,small⟩:=q.calls y
  have eval_:Evaluates p L l R R:=by
    intro j xs len
    let z:Read:=⟨s.b,q,y,j,xs,len⟩
    obtain ⟨t,ht,act⟩:=test_ z
    have cap:z.input.length≤size s.b:=(small j xs len).trans mono
    have bound:H*(z.input.length+1)^h≤R:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right cap 1) _)
    exact ⟨t,ht.trans bound,space_mono act (ht.trans bound)⟩
  have incidence:(p.x.I:ℝ)≤(d*k:ℕ)*p.x.w:=by exact_mod_cast sparse.occurs i
  obtain ⟨t,ht,act⟩:=process p k R R large incidence (sparse.width_ i) eval_
  let J:=B*(p.size+1)^b
  have lead:J≤Q:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (full.trans mono) 1) _)
  have room:Q*(1+R)+c*R≤P:=pay s.b
  have jp:J*(1+R)≤P:=(Nat.mul_le_mul_right _ lead).trans (by omega)
  have R0:Q≤Q*(1+R):=Nat.le_mul_of_pos_right _ (by omega)
  have exp_:K*rate p.x.w (max 1 (k:ℝ))≤(K*factor)*exponent (width s.b):=by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left (rate_bound s.b k large) K0
  have outer: (J:ℝ)*(1+(R:ℝ))≤(P:ℝ):=by exact_mod_cast jp
  exact ⟨t,ht.trans (mul_le_mul outer (Real.rpow_le_rpow_of_exponent_le (by norm_num) exp_) (by positivity) (by positivity)),
    space_mono act (show J+c*R≤P by omega)⟩

end Paper7.RegionHierarchy.Square
#print axioms Paper7.RegionHierarchy.Square.block_machine
