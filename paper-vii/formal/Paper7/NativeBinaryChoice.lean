import Paper7.NativePublicChoice
import Paper7.NativeFieldChoiceFile

/-! An actual binary row-choice field selects either its constant
program or the unique rectangular tile/mode program. The selector
protects the original field even if the selected program overwrites it. -/
namespace Paper7.NativeBinaryChoice
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def constantParams (k:ℕ):Fin k→Term (k+1):=fun i=>(Term.var i).up
def modeParams (k:ℕ):Fin (k+2)→Term (k+3):=
  Fin.lastCases (.var (Fin.last (k+2)))
    (Fin.lastCases (.var (Fin.last (k+1)).castSucc) (fun i=>.var i.castSucc.castSucc.castSucc))
def constantLift (F:Family k):Family (k+1):=Family.Window.place F (constantParams k) (.constant 0)
def modeLift (F:Family (k+2)):Family (k+3):=Family.Window.place F (modeParams k) (.constant 0)
def body (R K:Term k) (constant:Family k) (mode:Family (k+2)):Family (k+1):=
  NativePublicChoice.choose R.up K.up (.var (Fin.last k)) (constantLift constant) (modeLift mode)
def limit (R K:Term k):Term k:=(R.times K).plus (.constant 1)
def choose (R K s field live:Term k) (constant:Family k) (mode:Family (k+2)):Family k:=
  NativeFieldChoice.code (body R K constant mode) s (limit R K) field live

theorem constant_rows (F:Family k) (v:Fin k→ℕ) (j:ℕ):
    (constantLift F).rows (extend v j)=F.rows v:=by
  rw [constantLift,NativeFamilyCompose.zero_rows]
  congr 1
  funext i
  simp only [Family.Window.args,constantParams,Term.lifted,Term.eval]

theorem mode_rows (F:Family (k+2)) (v:Fin k→ℕ) (j u i:ℕ):
    (modeLift F).rows (extend (extend (extend v j) u) i)=F.rows (extend (extend v u) i):=by
  rw [modeLift,NativeFamilyCompose.zero_rows]
  congr 1
  funext q
  refine Fin.lastCases ?_ (fun r=>?_) q
  · simp [Family.Window.args,modeParams,Term.eval,extend]
  · refine Fin.lastCases ?_ (fun b=>?_) r
    · simp [Family.Window.args,modeParams,Term.eval,extend]
    · simp [Family.Window.args,modeParams,Term.eval,extend]

theorem zero_body (R K:Term k) (constant:Family k) (mode:Family (k+2)) (v:Fin k→ℕ):
    (body R K constant mode).rows (extend v 0)=constant.rows v:=by
  rw [body,NativePublicChoice.zero _ _ _ _ _ _ (by simp [Term.eval,extend]),constant_rows]

theorem pair_body (R K:Term k) (constant:Family k) (mode:Family (k+2)) (v:Fin k→ℕ)
    (u i:ℕ) (hu:u<R.eval v) (hi:i<K.eval v):
    (body R K constant mode).rows (extend v (NativePublicChoice.code (K.eval v) u i))=
      mode.rows (extend (extend v u) i):=by
  rw [body,NativePublicChoice.pair _ _ _ _ _ _ u i (by simpa only [Term.lifted] using hu)
    (by simpa only [Term.lifted] using hi) (by simp [Term.eval,Term.lifted,extend]),mode_rows]

theorem zero (R K s field live:Term k) (constant:Family k) (mode:Family (k+2))
    (v:Fin k→ℕ) (m:ℤ→Bool) (width:(limit R K).eval v≤2^(s.eval v+1))
    (raw:view m (field.eval v) (s.eval v+1)=(BitStream.low (s.eval v+1) 0 []).reverse):
    ∀j:ℕ,j<(NativeFieldChoice.addressLimit (body R K constant mode) (limit R K) live).eval v →
      rows 0 m ((choose R K s field live constant mode).rows v) j=rows 0 m (constant.rows v) j:=by
  have positive:0<(limit R K).eval v:=by simp only [limit,Term.plus,Term.times_value,Term.eval,Bin.eval];omega
  have selected:=NativeFieldChoice.value (body R K constant mode) s (limit R K) field live v 0 m width positive raw
  rw [zero_body] at selected
  exact selected

theorem pair (R K s field live:Term k) (constant:Family k) (mode:Family (k+2))
    (v:Fin k→ℕ) (m:ℤ→Bool) (u i:ℕ) (hu:u<R.eval v) (hi:i<K.eval v)
    (width:(limit R K).eval v≤2^(s.eval v+1))
    (raw:view m (field.eval v) (s.eval v+1)=
      (BitStream.low (s.eval v+1) (NativePublicChoice.code (K.eval v) u i) []).reverse):
    ∀j:ℕ,j<(NativeFieldChoice.addressLimit (body R K constant mode) (limit R K) live).eval v →
      rows 0 m ((choose R K s field live constant mode).rows v) j=rows 0 m (mode.rows (extend (extend v u) i)) j:=by
  have bound:NativePublicChoice.code (K.eval v) u i<(limit R K).eval v:=by
    have q:=Nat.mul_le_mul_right (K.eval v) (show u+1≤R.eval v by omega)
    rw [Nat.add_mul,Nat.one_mul] at q
    simp only [NativePublicChoice.code,limit,Term.plus,Term.times_value,Term.eval,Bin.eval]
    omega
  have selected:=NativeFieldChoice.value (body R K constant mode) s (limit R K) field live v
    (NativePublicChoice.code (K.eval v) u i) m width bound raw
  rw [pair_body _ _ _ _ _ u i hu hi] at selected
  exact selected

#print axioms zero
#print axioms pair
end Paper7.NativeBinaryChoice
