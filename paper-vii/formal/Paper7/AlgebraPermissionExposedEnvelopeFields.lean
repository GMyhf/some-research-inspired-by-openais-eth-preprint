import Paper7.PermissionBareHeaderProgram
import Paper7.AlgebraPermissionExposedReplySlice
import Paper7.AlgebraPermissionExposedResponseSource

/-! Parse the public dimensions directly from one standard envelope:
the formula length delimiter, the complete original signed CNF, and
the following raw native transcript. -/
namespace Paper7.PermissionExposedEnvelopeFields
open DefinitionalCNF PermissionIndexedFile PermissionBareHeader PermissionExposedReplySlice
  NativeBinary WordSimulation.MultiTape CircuitLanguages.Preparation ResidueSlices
open CircuitEncoding.Code (field field_length)
def wrap {n:ℕ} (F:CNF (Fin n)) (ys:List Bool):=delimiter (write F).length++write F++ys
theorem delim_len (n:ℕ):(delimiter n).length=n+1:=by simp [delimiter]
theorem size {n:ℕ} (F:CNF (Fin n)) (ys:List Bool):
    (wrap F ys).length=((write F).length+1)+((write F).length+ys.length):=by
  simp only [wrap,List.length_append,delim_len,Nat.add_assoc]

theorem prefix_head (before tail:List Bool) (b:ℕ):
    Head (memory (before++delimiter b++tail)) before.length b:=by
  let m:=memory (delimiter b++tail)
  have eq:delimiter b++tail=List.replicate b true++false::tail:=by simp [delimiter,List.append_assoc]
  have headed:NativeUnaryHeader.headed m b:=by dsimp only [m];rw [eq];exact (NativeUnaryHeader.unique_ b b tail).mpr rfl
  rw [List.append_assoc];constructor
  · intro i hi;rw [suffix_memory];exact headed.1 i hi
  · rw [suffix_memory];exact headed.2
theorem measured {n:ℕ} (F:CNF (Fin n)) (ys:List Bool):
    let L:=(write F).length;let B:=width n F.length;let m:=memory (wrap F ys)
    Head m 0 L ∧ Head m (L+1) B ∧ number m (L+1+(B+1)) B=n ∧ number m (L+1+(B+1)+B) B=F.length:=by
  let L:=(write F).length;let B:=width n F.length;let x:=delimiter L;let y:=delimiter B
  let rest:=field B n++field B F.length++clauses B F++ys
  have e:wrap F ys=x++y++rest:=by simp only [wrap,write,x,y,delimiter,L,B,rest,List.append_assoc]
  have first_:wrap F ys=x++(write F++ys):=by rw [wrap,List.append_assoc]
  let w:=wrap F ys
  have a:Head (memory w) 0 L:=by dsimp only [w];rw [first_];simpa only [List.nil_append,List.length_nil] using prefix_head [] (write F++ys) L
  have b:Head (memory w) (L+1) B:=by dsimp only [w];rw [e];exact (delim_len L) ▸ prefix_head x rest B
  have room:n+F.length+1≤2^B:=Nat.le_pow_clog (by decide) _
  have av:=slice_number (x++y) ((field B F.length++clauses B F)++ys) B n (by omega)
  have bv:=slice_number (x++y++field B n) (clauses B F++ys) B F.length (by omega)
  have h1:w=(x++y)++field B n++((field B F.length++clauses B F)++ys):=by dsimp only [w];rw [e];simp only [rest,List.append_assoc]
  have h2:w=(x++y++field B n)++field B F.length++(clauses B F++ys):=by dsimp only [w];rw [e];simp only [rest,List.append_assoc]
  rw [←h1,List.length_append,delim_len,delim_len] at av
  rw [←h2,List.length_append,List.length_append,delim_len,delim_len,field_length] at bv
  exact ⟨a,b,av,bv⟩

theorem suffix_ {n:ℕ} (F:CNF (Fin n)) (ys:List Bool):
    view (memory (wrap F ys)) ((write F).length+1) (write F++ys).length=write F++ys:=by
  let d:=delimiter (write F).length;let rhs:=write F++ys
  have read:=suffix_view d rhs 0 rhs.length
  rw [Nat.add_zero,delim_len] at read
  rw [wrap,List.append_assoc];exact read.trans (memory_view rhs)
#print axioms measured
end Paper7.PermissionExposedEnvelopeFields
