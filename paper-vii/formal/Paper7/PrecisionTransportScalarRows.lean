import Paper7.PrecisionTransportPublicFrame
import Paper7.NativeJetOddInverse

/-! The two publicly normalized integer coordinates are installed as
native scalars. The ordinary Newton rows and a physical native
multiplication produce the exact coefficient consumed by the row. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile.ScalarRows
open NativeBinary FinitePrecision PermissionJetRingRegisters PermissionJetProductCell NativeFinite
  WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter NativeMesh TruncatedProbeMenu Polynomial
open scoped Classical Polynomial
def code (w ell e:ℕ):List Row:=
  let S:=NativeJetStore.size w ell e;let T:=2*S;let I:=T+w*(e*e*e);let D:=I+S;let cap:=D+S
  NativeJetOddInverse.code w ell e S T I cap++NativeJetStore.product w ell e 0 I T D cap
def printed (w ell e:Term k):Family k:=
  let S:=NativeJetStore.sizeT w ell e;let T:=S.plus S;let I:=T.plus (w.times ((e.times e).times e));let D:=I.plus S;let cap:=D.plus S
  .seq (NativeJetOddInverse.codeT w ell e S T I cap) (NativeJetStore.productT w ell e (.constant 0) I T D cap)
theorem generated (w ell e:Term k) (v:Fin k→ℕ):(printed w ell e).rows v=code (w.eval v) (ell.eval v) (e.eval v):=by
  simp only [printed,code,Family.rows,NativeJetOddInverse.printed,NativeJetStore.product_rows,NativeJetStore.sizeT,NativeJetStore.size,Term.times_value,Term.plus,Term.eval,Bin.eval,two_mul]
theorem computed {a u M:ℕ} (i:Index a u M) (f:Base[X]) (monic:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (w ell:ℕ) (κ:Base→+*AlgebraWord f w ell) (m:ℤ→Bool):
    let W:=bitWidth i;let v:=normalized W (budget a u M) (left (M:=M) i.1 i.2.val) (right (M:=M) i.1 i.2.val)
    let S:=NativeJetStore.size w ell (n+1);let T:=2*S;let I:=T+w*((n+1)*(n+1)*(n+1));let D:=I+S
    rep f monic degree m 0 (v.1:AlgebraWord f w ell)→ rep f monic degree m S (v.2:AlgebraWord f w ell)→
    tableHolds m (n+1) T (table (n:=n) f w)→
    rep f monic degree (rows 0 m (code w ell (n+1))) D (κ (scaled i)):=by
  intro W v S T I D num den table_
  let R:=AlgebraWord f w ell;let cap:=D+S;let mid:=rows 0 m (NativeJetOddInverse.code w ell (n+1) S T I cap)
  have hs:=heights (M:=M) i.1 i.2
  have lx:(left (M:=M) i.1 i.2.val).natAbs<2^W:=(Nat.le_mul_of_pos_left _ (by decide:0<2)).trans_lt hs.1
  have ly:(right (M:=M) i.1 i.2.val).natAbs<2^W:=(Nat.le_mul_of_pos_left _ (by decide:0<2)).trans_lt hs.2
  obtain ⟨b,be⟩:=(scalar_product i W lx ly).2
  have cast:1-(v.2:R)=2*(b:R):=by
    simpa only [Int.cast_sub,Int.cast_one,Int.cast_mul,Int.cast_ofNat] using congrArg (fun z:ℤ=>(z:R)) be
  have odd_:(2:R)∣1-(v.2:R):=⟨_,cast⟩
  have end_:T+w*((n+1)*(n+1)*(n+1))≤I:=le_rfl
  have lim:S+S≤I:=by dsimp only [I,T];omega
  have dst:I+S≤cap+1:=by dsimp only [cap,D];omega
  have rr:=NativeJetOddInverse.inverted f monic degree m S T I cap (v.2:R)
    (lim.trans ((Nat.le_add_right I S).trans dst)) (end_.trans ((Nat.le_add_right I S).trans dst)) dst den table_ odd_
  have kept (j:ℕ) (lo:j<I):mid j=m j:=rr.1 j (by dsimp only [cap,D];omega) (Or.inl lo)
  have memnum:=PermissionJetRingRegisters.unchanged f monic degree (v.1:R) kept (show 0+S≤I by omega) num
  have memtab:=table_keep _ m mid kept end_ table_
  have ok:fits w ell (n+1) 0 I T (cap+1):=⟨by change 0+S≤cap+1;omega,dst,end_.trans ((Nat.le_add_right I S).trans dst)⟩
  have product:=NativeJetStore.product_value f monic degree mid 0 I T D cap (v.1:R) (Ring.inverse (v.2:R)) ok (show D+S≤cap+1 from Nat.le_succ _) memnum rr.2 memtab
  have same:(v.1:R)*Ring.inverse (v.2:R)=κ (scaled i):=by
    rw [←NativeJetOddInverse.inverse_one w (v.2:R) (NativeJetOddInverse.two_zero f w ell) odd_]
    exact scaled_word i W lx ly κ (NativeJetOddInverse.two_zero f w ell)
  rw [←same];change rep f monic degree (rows 0 m (_++_)) D _
  rw [rows_append];exact product.2
end Paper7.NativeRow.PublicFile.ScalarRows
#print axioms Paper7.NativeRow.PublicFile.ScalarRows.generated
#print axioms Paper7.NativeRow.PublicFile.ScalarRows.computed
