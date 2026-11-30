import Paper7.QuadraticVerifierPhysicalGateBatches
import Paper7.CircuitLanguageExplicitSource

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open CircuitLanguages.Preparation

def labels (G B from_ dst : Term k):Family k:=
  let j:=ResidueSlices.index k
  .each G ((ExplicitStack.Test.declared from_.up B.up j).code (dst.up.plus j))

theorem label_values (G B from_ dst : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (a : ℕ)
    (fits : from_.eval v+B.eval v≤dst.eval v)
    (original : ExplicitAddress.numeric m (from_.eval v) (B.eval v)=a):
    let o:=rows 0 m ((labels G B from_ dst).rows v)
    (∀j<G.eval v,o (dst.eval v+j:ℕ)=decide (a=j)) ∧ agree (dst.eval v) o m:=by
  let jTerm:=ResidueSlices.index k
  let dest:=dst.up.plus jTerm
  let test:=ExplicitStack.Test.declared from_.up B.up jTerm
  have done_:=batch G (test.code dest) v m (dst.eval v) 1 (fun i _=>decide (a=i)) (by
    intro i hi old prior
    let v':=CounterCode.Stmt.Emitter.extend v i
    have j:jTerm.eval v'=i:=by simp [jTerm,ResidueSlices.index,v',Term.eval,CounterCode.Stmt.Emitter.extend]
    have d:dest.eval v'=dst.eval v+i:=by change dst.up.eval v'+jTerm.eval v'=_;rw [j,Term.lifted]
    have safe:test.safe v' (dest.eval v'):=by
      change from_.up.eval v'+B.up.eval v'≤dest.eval v' ∧ jTerm.eval v'≤dest.eval v'
      rw [j,d,Term.lifted,Term.lifted];omega
    have read_:ResidueSlices.number old (from_.eval v) (B.eval v)=a:=
      (ExplicitStack.number_stable _ _ _ _ _ prior fits).trans original
    obtain ⟨bit,keep⟩:=test.actual dest v' old safe old (fun _ _=>rfl)
    change _=decide (ResidueSlices.number old (from_.up.eval v') (B.up.eval v')=jTerm.eval v') at bit
    rw [Term.lifted,Term.lifted,j,read_,d] at bit
    constructor
    · intro h small;have zero:h=0:=by omega
      simpa only [zero,Nat.mul_one,Nat.add_zero] using bit
    · intro z hz;apply keep z;simpa only [d,Nat.mul_one] using hz)
  exact ⟨fun j hj=>by simpa only [Nat.mul_one,Nat.add_zero] using done_.1 j hj 0 Nat.zero_lt_one,done_.2⟩

def labelBase (a B i : Term k):=a.plus (i.times B)
theorem labelBase_value (a B i : Term k) (v : Fin k→ℕ):(labelBase a B i).eval v=a.eval v+i.eval v*B.eval v:=by
  simp only [labelBase,Term.plus,Term.eval,Bin.eval,Term.times_value]

def matrix (T G B a b : Term k):Family k:=
  let s:=ResidueSlices.index k
  .each T (labels G.up B.up (labelBase a.up B.up s) (labelBase b.up G.up s))

theorem matrix_values (T G B a b : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (name : ℕ→ℕ)
    (fits : a.eval v+T.eval v*B.eval v≤b.eval v)
    (read_ : ∀i<T.eval v,ExplicitAddress.numeric m (a.eval v+i*B.eval v) (B.eval v)=name i):
    Frames m (b.eval v) (G.eval v) (T.eval v) (fun i j=>decide (name i=j)) (rows 0 m ((matrix T G B a b).rows v)):=by
  apply batch;intro i hi old prior
  let s:=ResidueSlices.index k;let v':=CounterCode.Stmt.Emitter.extend v i
  let from_:=labelBase a.up B.up s;let dst:=labelBase b.up G.up s
  have j:s.eval v'=i:=by simp [s,ResidueSlices.index,v',Term.eval,CounterCode.Stmt.Emitter.extend]
  have p:from_.eval v'=a.eval v+i*B.eval v:=by dsimp only [from_];rw [labelBase_value,j,Term.lifted,Term.lifted]
  have q:dst.eval v'=b.eval v+i*G.eval v:=by dsimp only [dst];rw [labelBase_value,j,Term.lifted,Term.lifted]
  have edge:(a.eval v+i*B.eval v)+B.eval v≤b.eval v:=by
    have z:=Nat.mul_le_mul_right (B.eval v) hi;rw [Nat.succ_mul] at z;omega
  have result:=label_values G.up B.up from_ dst v' old (name i) (by rw [p,q,Term.lifted];omega)
    (by rw [p,Term.lifted];exact (ExplicitStack.number_stable _ _ _ _ _ prior edge).trans (read_ i hi))
  simpa only [q,v',Term.lifted] using result

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.matrix_values
