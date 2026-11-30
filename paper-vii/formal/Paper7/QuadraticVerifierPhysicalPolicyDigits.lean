import Paper7.QuadraticVerifierPhysicalPolicyGrid
import Paper7.QuadraticVerifierPhysicalGateDense
import Paper7.NativePublicBinaryField
import Paper7.CircuitLanguageExactWidthSharpNumerals

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open NativeBinary NativeJetBinaryPower CircuitEncoding CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

theorem amount (xs : List Bool):CountCompiler.Sharp.amount xs=exponent xs:=by
  induction xs using List.reverseRecOn with
  | nil=>rfl
  | append_singleton xs a ih=>
    rw [CountCompiler.Sharp.append_amount,exponent_snoc,ih];cases a <;>simp [CountCompiler.Sharp.amount] <;>omega

theorem binary_field (B j : ℕ) (fit:j<2^B):(BitStream.low B j []).reverse=Code.field B j:=by
  have h:=CountCompiler.Sharp.canonical_field ((BitStream.low B j []).reverse)
  rw [amount,padded_exact B j fit,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero] at h;exact h.symm

def numeral (B j b : Term k):Family k:=
  let d:=B.minus (.constant 1);let h:=b.plus B
  .seq (NativePublicBinary.code d j h) (copyTemplate B (ResidueDigits.limit d j h) b)

theorem numeral_value (B j b : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (pos:0<B.eval v) (fit:j.eval v<2^B.eval v):
    let out:=rows 0 m ((numeral B j b).rows v)
    view out (b.eval v) (B.eval v)=Code.field (B.eval v) (j.eval v) ∧ agree (b.eval v) out m:=by
  let d:=B.minus (.constant 1);let h:=b.plus B;let a:=ResidueDigits.limit d j h
  let mid:=rows 0 m ((NativePublicBinary.code d j h).rows v)
  have sz:d.eval v+1=B.eval v:=by change B.eval v-1+1=B.eval v;omega
  obtain ⟨file,old⟩:=NativePublicBinary.generated d j h v m
  rw [sz,binary_field _ _ fit] at file
  have hi:= (ResidueDigits.space d j h v).2
  have room:b.eval v+B.eval v≤a.eval v:=Nat.le_of_lt hi
  simp only [numeral,Family.rows,rows_append,copy_template]
  exact ⟨(copy_value _ _ _ mid (Or.inr room)).trans file,fun i lt=>(copy_other _ _ _ _ mid (Or.inl lt)).trans (old i (by change i≤b.eval v+B.eval v;omega))⟩

def numerals (G B h : Term k):Family k:=.each G (numeral B.up (last k) (labelBase h.up B.up (last k)))
theorem numerals_value (G B h : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (pos:0<B.eval v) (cap:G.eval v≤2^B.eval v):
    Frames m (h.eval v) (B.eval v) (G.eval v) (fun i j=>byte (Code.field (B.eval v) i) j) (rows 0 m ((numerals G B h).rows v)):=by
  apply batch;intro i hi old _
  let u:=CounterCode.Stmt.Emitter.extend v i;let dst:=labelBase h.up B.up (last k)
  have addr:dst.eval u=h.eval v+i*B.eval v:=by simp only [dst,u,labelBase_value,Term.lifted,last_value]
  have work:=numeral_value B.up (last k) dst u old (by simpa only [u,Term.lifted] using pos)
    (by simpa only [u,Term.lifted,last_value] using hi.trans_le cap)
  rw [addr,Term.lifted,last_value] at work
  exact ⟨fun j hj=>byte_view _ _ _ _ work.1 j hj,work.2⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy.numerals_value

