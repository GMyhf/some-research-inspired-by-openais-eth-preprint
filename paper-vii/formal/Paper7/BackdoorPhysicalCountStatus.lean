import Paper7.BackdoorPhysicalCountAdvance

namespace Paper7.QuadraticVerifier.BackdoorCount.Branches.State
open Explicit Explicit.Scan CircuitBlocks.Boundary CircuitBlocks.Boundary.BlockEntry CircuitBlocks.Boundary.Source
open NativeBinary CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat Public PermissionBareRecordRelation RankReduction.Physical.GateQueries

def done_ (N R S:Term k):Rel k:=.ex (wide N) (.and (.read (ordinalCell (table N R S).up N.up N.up index)) (.read ((cursor N R S).up.plus index)))

theorem terminal (B:Support n) (j:ℕ) (le_:j<2^B.card):(j+1).testBit B.card=true ↔ j+1=2^B.card:=by
  have plus:j+1≤2^B.card:=le_
  constructor
  · intro on_;by_contra h
    have off:=Nat.testBit_lt_two_pow (lt_of_le_of_ne plus h)
    exact Bool.false_ne_true (off.symm.trans on_)
  · rintro h;rw [h,Nat.testBit_eq_decide_div_mod_eq,Nat.div_self (pow_pos (by decide:0<2) _)];decide

theorem checked (N R S:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) {L:BackdoorCount.Input n r} {B:Support n} {j acc amount:ℕ}
    (h:Updated m N R S v L B j acc amount) (nv:N.eval v=n) (bound:j<2^B.card):
    (done_ N R S).holds v m ((ceiling N R S).eval v) ↔ j+1=2^B.card:=by
  let q:=(table N R S).eval v;let c:=(cursor N R S).eval v;let C:=(ceiling N R S).eval v
  have cap:C=q+(n+1)*(n+1):=by change (endRank (table N R S) N).eval v=_;rw [rank_end,nv]
  have before:q=c+(n+1):=by change c+(N.eval v+1)=_;rw [nv]
  have small:B.card≤n:=by simpa using Finset.card_le_univ B
  have one (i:ℕ) (hi:i<n+1):
      ((ordinalCell (table N R S).up N.up N.up index).eval (extend v i)<C ∧ m ((ordinalCell (table N R S).up N.up N.up index).eval (extend v i))=true) ∧
      (((cursor N R S).up.plus index).eval (extend v i)<C ∧ m (((cursor N R S).up.plus index).eval (extend v i))=true) ↔
      B.card=i ∧ (j+1).testBit i=true:=by
    have target:(ordinalCell (table N R S).up N.up N.up index).eval (extend v i)=q+n*(n+1)+i:=by
      change (table N R S).up.eval (extend v i)+(N.up.times (wide N.up)).eval (extend v i)+index.eval (extend v i)=_
      rw [Term.times_value,Term.lifted,Term.lifted,index_value];change q+N.eval v*(N.up.eval (extend v i)+1)+i=_;rw [Term.lifted,nv]
    have addr:((cursor N R S).up.plus index).eval (extend v i)=c+i:=by change (cursor N R S).up.eval (extend v i)+index.eval (extend v i)=_;rw [Term.lifted,index_value]
    have below: q+n*(n+1)+i<C:=by rw [cap];exact within q (n+1) (n+1) n i (Nat.lt_succ_self _) hi
    have tag:=h.rank n (Nat.lt_succ_self n) i hi
    change m (q+n*(n+1)+i:ℕ)=decide (CompactRank.count (memAt B) n=i) at tag
    rw [target,addr,tag,LeafSource.size,decide_eq_true_eq,digit m c (n+1) (j+1) h.next i hi]
    exact ⟨fun x=>⟨x.1.2,x.2.2⟩,fun x=>⟨⟨below,x.1⟩,⟨by omega,x.2⟩⟩⟩
  change (∃i<N.eval v+1,_) ↔ _;rw [nv,←terminal B j bound]
  constructor
  · rintro ⟨i,hi,good⟩;obtain ⟨eq,on_⟩:=(one i hi).mp good;rw [eq];exact on_
  · intro on_;exact ⟨B.card,Nat.lt_succ_of_le small,(one _ (Nat.lt_succ_of_le small)).mpr ⟨rfl,on_⟩⟩

end Paper7.QuadraticVerifier.BackdoorCount.Branches.State
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Branches.State.checked

