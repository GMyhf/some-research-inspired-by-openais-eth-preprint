import Paper7.NativeHermiteOriginProgram
import Paper7.NativeBinaryPaddedCodec
import Paper7.AlgebraPermissionExposedSliceFile

/-! One standard finite binary source produces an unreduced signed
fraction. Both actual output words are present and decode uniquely to
the heterogeneous integer Hermite formula. -/
noncomputable section
namespace Paper7.NativeHermiteMachine.Coefficients
open HermiteEmitter NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def readSigned (w:ℕ) (xs:List Bool):ℤ:=NativeIntegerCRT.centered (2^w) (NativeJetBinaryPower.exponent xs.reverse)
theorem read_word (w:ℕ) (z:ℤ) (fit:2*z.natAbs<2^w):readSigned w (encode w (z:Word w))=z:=by
  rw [readSigned,encode,NativeJetBinaryPower.padded_exact _ _ (ZMod.val_lt _)]
  apply NativeIntegerCRT.centered_unique (2^w) _ z (ZMod.val_lt _) fit
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,sub_self]

def source (Q H b:ℕ) (x:ℕ→ℤ) (n:ℕ→ℕ) (i j:ℕ):Input:=
  RawFamily.binarySource (by decide:6≤252) (args Q H i (n i) j b) (words (outputWidth Q H b*n i) Q H x n)

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun N=>A*(N+1)^e) ∧
    ∀Q H b,∀(x:ℕ→ℤ) (n:ℕ→ℕ) (i:Fin Q) (j:Fin (n i.val)),
    (∀t<Q,n t≤H)→(∀t<Q,|x t|≤(2:ℤ)^b)→∀injective:Function.Injective (atFin Q x),
    let W:=outputWidth Q H b*n i.val;let p:=emit (atFin Q x) (atFin Q n) i j.val
    let bits:=Fields.bits (f (source Q H b x n i.val j.val))
    bits=encode W (p.1:Word W)++encode W (p.2:Word W) ∧
      let num:=readSigned W (bits.take W);let den:=readSigned W (bits.drop W)
      num=p.1 ∧ den=p.2 ∧ den≠0 ∧
        NativeHermite.weight (HermiteInteger.nodes (atFin Q x)) (HermiteInteger.injective _ injective)
          (atFin Q n) i j=(num:ℚ)/den:=by
  obtain ⟨D,o,f,A,e,clock,printed⟩:=PermissionExposedSliceFile.ordinary machine (by decide:6≤252) answer width
  refine ⟨D,o,f,A,e,clock,?_⟩;intro Q H b x n i j fit height injective
  let W:=outputWidth Q H b*n i.val;let xs:=atFin Q x;let ns:=atFin Q n;let p:=emit xs ns i j.val
  have result_:=(printed (args Q H i.val (n i.val) j.val b) (words W Q H x n)).trans (output Q H b x n i j fit height)
  dsimp only;refine ⟨result_,?_⟩
  change Fields.bits (f (source Q H b x n i.val j.val))=encode W (p.1:Word W)++encode W (p.2:Word W) at result_
  rw [result_]
  let v:=heightExponent Q H b
  have bounds:=magnitude xs ns i (fun t=>fit t.val t.isLt) b (fun t=>height t.val t.isLt) j
  have room:outputWidth Q H b≤W:=Nat.le_mul_of_pos_right _ ((Nat.zero_le _).trans_lt j.isLt)
  have digits (z:ℤ) (small:|z|≤(2:ℤ)^v):2*z.natAbs<2^W:=by
    have h:z.natAbs≤2^v:=by exact_mod_cast ((Int.natCast_natAbs z) ▸ small:((z.natAbs:ℕ):ℤ)≤2^v)
    have le_:v+2≤W:=room
    have base:0<2^v:=Nat.two_pow_pos _
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide:0<2) le_)
    rw [pow_succ,pow_succ];omega
  have len:(encode W (p.1:Word W)).length=W:=encode_length _
  have halves (y z:List Bool) (l:y.length=W):(y++z).take W=y ∧ (y++z).drop W=z:=⟨List.take_left' l,List.drop_left' l⟩
  obtain ⟨first,second⟩:=halves _ (encode W (p.2:Word W)) len
  rw [first,second,read_word W p.1 (digits _ bounds.1),read_word W p.2 (digits _ bounds.2)]
  exact ⟨rfl,rfl,certified xs ns i injective j⟩
end Paper7.NativeHermiteMachine.Coefficients
#print axioms Paper7.NativeHermiteMachine.Coefficients.ordinary
