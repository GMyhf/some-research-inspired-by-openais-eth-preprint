import Paper7.AlgebraPermissionExposedInputFile
import Paper7.NativeUnaryHeaderBytes

/-! Read the three public dimensions directly from the unique unary
delimiter and the two consecutive MSB-first fields of the original CNF.
The clauses may be empty and the declared variable list may be unused. -/
namespace Paper7.PermissionBareHeader
open DefinitionalCNF PermissionIndexedFile NativeBinary CircuitLanguages.Preparation
open CircuitEncoding.Code (field field_length)
open NativeUnaryHeader
variable {n:ℕ} (F:CNF (Fin n))
def delimiter (B:ℕ):=List.replicate B true++[false]

theorem correct_width (b:ℕ):headed (memory (write F)) b ↔ b=width n F.length:=by
  let B:=width n F.length
  let tail:=field B n++field B F.length++clauses B F
  have src:write F=List.replicate B true++false::tail:=by simp only [write,B,tail,List.append_assoc,List.cons_append,List.nil_append]
  rw [src];exact unique_ b B tail

theorem slice_number (xs ys:List Bool) (b x:ℕ) (fit:x<2^b):
    ResidueSlices.number (memory (xs++field b x++ys)) xs.length b=x:=by
  have v:=PermissionExposedInputFile.at_slice xs (field b x) ys
  rw [field_length] at v
  have a:ResidueSlices.rawBits (memory (xs++field b x++ys)) xs.length b=FiniteThreshold.digits b x:=by
    funext i;exact view_field _ _ _ _ v i
  exact (congrArg FiniteThreshold.number a).trans (FiniteThreshold.number_digits _ _ fit)

theorem numbers:let B:=width n F.length;let m:=memory (write F)
    ResidueSlices.number m (B+1) B=n ∧ ResidueSlices.number m (B+1+B) B=F.length:=by
  let B:=width n F.length;let h:=delimiter B
  have size:h.length=B+1:=by simp [h,delimiter]
  have room:n+F.length+1≤2^B:=Nat.le_pow_clog (by decide) _
  have a:=slice_number h (field B F.length++clauses B F) B n (by omega)
  have b:=slice_number (h++field B n) (clauses B F) B F.length (by omega)
  have src₁:write F=h++field B n++(field B F.length++clauses B F):=by simp only [write,h,delimiter,B,List.append_assoc]
  have src₂:write F=(h++field B n)++field B F.length++clauses B F:=rfl
  rw [←src₁,size] at a
  rw [←src₂,List.length_append,size,field_length] at b
  exact ⟨a,b⟩

theorem limits:width n F.length<(write F).length ∧ F.length≤(write F).length:=by
  rw [PermissionIndexedFile.length];omega

end Paper7.PermissionBareHeader
#print axioms Paper7.PermissionBareHeader.numbers
