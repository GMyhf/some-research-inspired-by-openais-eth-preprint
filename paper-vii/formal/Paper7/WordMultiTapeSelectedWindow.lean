import Paper7.WordMultiTapeFamilyWindow
import Paper7.CircuitLanguageFamilyFileEmission

/-! The same guarded file selection runs after relocating a whole
record program. Both addresses of each fetch pair shift together. -/
namespace Paper7.CircuitLanguages.Preparation.FamilyFile
open WordSimulation.MultiTape Interpreter CounterCode.Stmt.Emitter

def Selection.place (s : Selection k) (b : Term k):Selection k:=
  ⟨s.count,b.up.plus s.active,b.up.plus s.value⟩
def shiftedPair (b : ℕ) (x : ℕ×ℕ):ℕ×ℕ:=(b+x.1,b+x.2)
theorem shifted_pairs (s : Selection k) (b : Term k) (v : Fin k→ℕ):
    (s.place b).pairs v=(s.pairs v).map (shiftedPair (b.eval v)):=by
  simp only [Selection.place,Selection.pairs,List.map_map,Term.plus,Term.eval,Bin.eval,Term.lifted,Function.comp_def,shiftedPair]

theorem shifted_fields (b : ℕ) (phys logi : ℤ→Bool) (h:Flat.Corresponds (b+·) phys logi) (ps : List (ℕ×ℕ)):
    Guarded.fields phys 0 (ps.map (shiftedPair b))=Guarded.fields logi 0 ps:=by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>simp only [List.map_cons,Guarded.fields,shiftedPair,zero_add,ih];rw [h p.1,h p.2]

theorem shifted_result (A : Family k) (s : Selection k) (b : Term k) (v : Fin k→ℕ) (phys logi : ℤ→Bool)
    (h:Flat.Corresponds (b.eval v+·) phys logi):
    result (Family.Window.place A Term.var b) (s.place b) v phys=result A s v logi:=by
  let p:Fin k→Term k:=Term.var
  have hv:Family.Window.args p v=v:=rfl
  have eq:=(Family.Window.run_exact A p b v phys logi h).1
  rw [hv] at eq
  rw [result,result,shifted_pairs];exact shifted_fields _ _ _ eq _

end Paper7.CircuitLanguages.Preparation.FamilyFile
#print axioms Paper7.CircuitLanguages.Preparation.FamilyFile.shifted_result
