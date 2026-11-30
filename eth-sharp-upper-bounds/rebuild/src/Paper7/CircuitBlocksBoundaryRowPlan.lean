import Paper7.CircuitBlocksBoundaryWordPlan

namespace Paper7.CircuitBlocks.Boundary.Emit
open Source SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages.Relativized
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

structure Bank (A : Type) where
  n:A
  b:A
  pins:A
  links:A
  pRank:A
  lRank:A
  powers:A
  limit:A
  bits:A

def Bank.map (f:A→B) (z:Bank A):Bank B:=⟨f z.n,f z.b,f z.pins,f z.links,f z.pRank,f z.lRank,f z.powers,f z.limit,f z.bits⟩
def Bank.vals (z:Bank (Term k)) (v:Fin k→ℕ):Bank ℕ:=z.map (Term.eval v)
def Bank.up (z:Bank (Term k)):Bank (Term (k+1)):=z.map Term.up
theorem Bank.lift (z:Bank (Term k)) (v:Fin k→ℕ) (j:ℕ):z.up.vals (extend v j)=z.vals v:=by
  cases z;simp only [Bank.vals,Bank.up,Bank.map,Term.lifted]

structure Loaded (O : Owners w g b) (p : Program (Gate (Fin w)) g) (Y X : Fin (wires O p*2)→Bool)
    (m : ℤ→Bool) (cap u : ℕ) (c:Bank ℕ):Prop where
  n:c.n=(w+g)*b
  blocks:c.b=b
  ranks:Ranks O p m c.pins c.links c.pRank c.lRank
  frame:∀z∈[c.pins,c.links],z+c.n≤cap
  rankSpace:∀z∈[c.pRank,c.lRank],z+(c.n+1)*(c.n+1)≤cap
  power:Powers m c.powers c.limit cap
  small:b+2*c.n+1≤c.limit
  room:c.limit+1≤u
  endBits:c.bits+(wires O p*2)*2≤cap
  input:∀e:Fin (wires O p*2),view m (c.bits+e.val*2) 2=[Y e,X e]

structure Fmt (A : Type) where
  pins:A
  vw:A
  cw:A
def Fmt.map (f:A→B) (z:Fmt A):Fmt B:=⟨f z.pins,f z.vw,f z.cw⟩
def Fmt.up (z:Fmt (Term k)):Fmt (Term (k+1)):=z.map Term.up
def Fmt.vals (z:Fmt (Term k)) (v:Fin k→ℕ):Fmt ℕ:=z.map (Term.eval v)
theorem Fmt.lift (z:Fmt (Term k)) (v:Fin k→ℕ) (j:ℕ):z.up.vals (extend v j)=z.vals v:=by cases z;simp only [Fmt.vals,Fmt.up,Fmt.map,Term.lifted]
def dims (O : Owners w g b) (p : Program (Gate (Fin w)) g):Fmt ℕ:=⟨total O p,(vertices O p).size,(wires O p).size⟩

theorem sizes (O : Owners w g b) (p : Program (Gate (Fin w)) g):
    total O p≤(w+g)*b ∧ linkCount O p≤(w+g)*b:=⟨Ordinal.bound ..,Ordinal.bound ..⟩

def row (c:Bank (Term k)) (d:Fmt (Term k)) (x y e:Term k):Plan k:=
  .seq (word c.powers c.limit d.vw x) (.seq (word c.powers c.limit d.cw y) (interval (c.bits.plus (e.times (.constant 2))) (.constant 2)))

theorem spelled_row (c:Bank (Term k)) (d:Fmt (Term k)) (x y a:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap u:ℕ)
    (O:Owners w g b) (p:Program (Gate (Fin w)) g) (Y X:Fin (wires O p*2)→Bool)
    (ready:Loaded O p Y X m cap u (c.vals v)) (shape:d.vals v=dims O p) (e:Fin (wires O p*2))
    (ed:a.eval v=e.val) (lhs:x.eval v=(leftId O p e).val) (rhs:y.eval v=(rightId O p e).val):
    text_ u m cap (row c d x y a) v=NativePhysicalSlots.File.edgeRow (NativeGraphTrial.endpoints (leftId O p) (rightId O p)) Y X e.val:=by
  have vw:d.vw.eval v=(vertices O p).size:=congrArg Fmt.vw shape
  have cw:d.cw.eval v=(wires O p).size:=congrArg Fmt.cw shape
  obtain ⟨vp,vc⟩:=sizes O p
  have small:b+2*((w+g)*b)+1≤c.limit.eval v:=by simpa only [←ready.n] using ready.small
  have vbound:vertices O p≤c.limit.eval v:=by unfold vertices;omega
  have wbound:wires O p≤c.limit.eval v:=by unfold wires;omega
  have capV:(vertices O p).size≤c.limit.eval v:=(Nat.size_le.mpr Nat.lt_two_pow_self).trans vbound
  have capW:(wires O p).size≤c.limit.eval v:=(Nat.size_le.mpr Nat.lt_two_pow_self).trans wbound
  have use:c.limit.eval v+1≤u:=ready.room
  let pos:=c.bits.plus (a.times (.constant 2))
  have at_:pos.eval v=c.bits.eval v+e.val*2:=by change c.bits.eval v+(a.times (.constant 2)).eval v=_;rw [Term.times_value,ed];rfl
  have edges:=ready.endBits
  change c.bits.eval v+(wires O p*2)*2≤cap at edges
  have fit:c.bits.eval v+e.val*2+2≤cap:=by have h:=Nat.mul_le_mul_right 2 e.isLt;rw [Nat.succ_mul] at h;omega
  have r0:=word_ c.powers c.limit d.vw x u v m cap ready.power (by rw [vw];omega) (vw ▸ capV) (lhs ▸ (leftId O p e).isLt.le.trans vbound)
     (by rw [lhs,vw];exact (leftId O p e).isLt.trans (Nat.size_le.mp le_rfl))
  have r1:=word_ c.powers c.limit d.cw y u v m cap ready.power (by rw [cw];omega) (cw ▸ capW) (rhs ▸ (rightId O p e).isLt.le.trans wbound)
     (by rw [rhs,cw];exact (rightId O p e).isLt.trans (Nat.size_le.mp le_rfl))
  have values:=interval_ pos (.constant 2) u v m cap (by change 2≤u;omega) (by change pos.eval v+2≤cap;rwa [at_])
  rw [at_] at values
  change _++(_++text_ u m cap (interval pos (.constant 2)) v)=_
  have two:view m (c.bits.eval v+e.val*2) ((.constant 2:Term k).eval v)=[Y e,X e]:=ready.input e
  rw [r0,r1,values,two,vw,cw,lhs,rhs]
  simp only [NativePhysicalSlots.File.edgeRow,edgeIndex,dif_pos e.isLt,Bool.false_eq_true,if_false,if_true,bitAt,NativeGraphTrial.endpoints]

end Paper7.CircuitBlocks.Boundary.Emit
#print axioms Paper7.CircuitBlocks.Boundary.Emit.spelled_row

