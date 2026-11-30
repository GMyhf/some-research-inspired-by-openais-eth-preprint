import Paper7.NormalBarrierModulusPhysicalTest

/-! One real counter word supplies the low coefficients for every legal
trial degree. The fixed public degree loop includes degree one and the
entire half-degree endpoint. A zero half-degree has no monic trial. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan
open QuadraticVerifier QuotientRecovery QuotientRecovery.BinaryBasis RankReduction.Tape PermissionBareRecordRelation
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def blockAt (n h base j:Term k):=base.plus ((stepSpace n h).times j)
def degrees (n h p s base:Term k):Family k:=
  .each h (round n.up h.up p.up s.up index (blockAt n.up h.up base.up index))
theorem block_at (n h base j:Term k) (v:Fin k→ℕ):
    (blockAt n h base j).eval v=base.eval v+stepCost (n.eval v) (h.eval v)*j.eval v:=by
  change base.eval v+((stepSpace n h).times j).eval v=_
  rw [Term.times_value,cost_]

theorem all_degrees (n h p s base:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (poly:Row N) (seed:ℕ)
    (size:n.eval v=N) (space:p.eval v+N≤base.eval v ∧ s.eval v+h.eval v≤base.eval v)
    (candidate:Encodes m (p.eval v) poly) (low:∀i<h.eval v,m (s.eval v+i:ℕ)=seed.testBit i):
    let out:=rows 0 m ((degrees n h p s base).rows v)
    agree (base.eval v) out m ∧ out ((blockAt n h base h).eval v)=(m (base.eval v) || degreePrefix poly seed (h.eval v)):=by
  let K:=stepCost N (h.eval v);let B:=base.eval v;let I:=fun j=>B+K*j
  let body:=round n.up h.up p.up s.up index (blockAt n.up h.up base.up index)
  let P:=fun j (z:ℤ→Bool)=>agree B z m ∧ z (I j)=(m B || degreePrefix poly seed j)
  have ini:P 0 m:=⟨fun _ _=>rfl,by simp [I,degreePrefix]⟩
  have next_ (j:ℕ) (lt:j<h.eval v) (z:ℤ→Bool) (old:P j z):P (j+1) (rows 0 z (body.rows (extend v j))):=by
    let u:=extend v j;let acc:=blockAt n.up h.up base.up index
    have N':n.up.eval u=N:=(Term.lifted ..).trans size;have H:h.up.eval u=h.eval v:=Term.lifted ..
    have b:acc.eval u=I j:=by rw [block_at,N',H];change base.up.eval (extend v j)+K*index.eval (extend v j)=_;rw [Term.lifted,index_value]
    have t:(nextFlag n.up h.up acc).eval u=I (j+1):=by
      change acc.eval u+(stepSpace n.up h.up).eval u=_
      rw [b,cost_,N',H];simp [I,K,Nat.mul_succ,Nat.add_assoc]
    have prev:B≤I j:=Nat.le_add_right ..
    have pr:p.up.eval u=p.eval v:=Term.lifted ..;have sr:s.up.eval u=s.eval v:=Term.lifted ..
    have got:=tested n.up h.up p.up s.up index acc u z poly seed j N' (index_value ..) (H.symm ▸ lt)
      (by rw [pr,H,sr,b];exact ⟨space.1.trans prev,space.2.trans prev⟩)
      (by rw [pr];exact fun i=>(old.1 _ (by have H':=i.isLt;omega)).trans (candidate i))
      (by rw [H,sr];intro i hi;exact (old.1 _ (by omega)).trans (low i hi))
    refine ⟨fun i hi=>(got.1 _ (b.symm ▸ hi.trans_le prev)).trans (old.1 _ hi),?_⟩
    rw [←t];apply got.2.trans
    rw [b,old.2,degree_succ,Bool.or_assoc]
  have fin:=NativeGraphCounter.folded body h v m P ini next_
  refine ⟨fin.1,?_⟩;rw [block_at,size];exact fin.2

end Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.all_degrees

