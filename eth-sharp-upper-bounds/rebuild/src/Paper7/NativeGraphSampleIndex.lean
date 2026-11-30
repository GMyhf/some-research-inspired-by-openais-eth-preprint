import Paper7.NativeGraphLabelScore
import Paper7.PermissionBareTurnWord
import Paper7.NativePhysicalBinaryRead

/-! Decode each sampled edge pair and all four independent candidate
words using bounded public additions and multiplications. The fourth
word counter participates even when all incident vertices alias. -/
namespace Paper7.NativeGraphLabels
open NativePhysicalSlots.Packing WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation PermissionBarePhysicalField
def serial (W E:ℕ) (xs:Fin 6→ℕ):ℕ:=
  (xs 2+W*(xs 3+W*(xs 4+W*xs 5)))+W^4*(xs 1+E*xs 0)
def parts (z:Case E a):Fin 6→ℕ:=![z.1.1.val,z.1.2.val,(finFunctionFinEquiv (z.2 0)).val,
  (finFunctionFinEquiv (z.2 1)).val,(finFunctionFinEquiv (z.2 2)).val,(finFunctionFinEquiv (z.2 3)).val]
theorem encoded (z:Case E a):(record E a z).val=serial (W a) E (parts z):=by
  change ((words a) z.2).val+(W a)^4*(z.1.2.val+E*z.1.1.val)=_
  congr 1
  let ws:Fin 4→Fin (W a):=fun j=>finFunctionFinEquiv (z.2 j)
  change (finFunctionFinEquiv ws).val=_
  rw [finFunctionFinEquiv_apply,Fin.sum_univ_four]
  change ws 0*W a^0+ws 1*W a^1+ws 2*W a^2+ws 3*W a^3=ws 0+W a*(ws 1+W a*(ws 2+W a*ws 3))
  ring

def domain (E W:ℕ) (xs:Fin 6→ℕ):Prop:=xs 0<E ∧ xs 1<E ∧ ∀j:Fin 4,xs (Fin.natAdd 2 j)<W

theorem original_tuple (z:Case E a):domain E (W a) (parts z):=by
  refine ⟨z.1.1.isLt,z.1.2.isLt,?_⟩;intro i;fin_cases i <;> exact Fin.isLt _

def tuple (xs:Fin 6→ℕ) (h:domain E (W a) xs):Case E a:=
  ((⟨xs 0,h.1⟩,⟨xs 1,h.2.1⟩),fun j=>finFunctionFinEquiv.symm ⟨xs (Fin.natAdd 2 j),h.2.2 j⟩)
theorem tuple_parts (xs:Fin 6→ℕ) (h:domain E (W a) xs):parts (tuple xs h)=xs:=by
  funext i;fin_cases i <;>simp [tuple,parts]

def power4 (W:Term k):Term k:=(W.times W).times (W.times W)
def indexT (E W:Term k) (z:Fin 6→Term k):Term k:=
  ((z 2).plus (W.times ((z 3).plus (W.times ((z 4).plus (W.times (z 5))))))).plus
    ((power4 W).times ((z 1).plus (E.times (z 0))))
theorem index_value_ (E W:Term k) (z:Fin 6→Term k) (v:Fin k→ℕ):
    (indexT E W z).eval v=serial (W.eval v) (E.eval v) (fun i=>(z i).eval v):=by
  simp only [indexT,serial,power4,Term.plus,Term.eval,Bin.eval,Term.times_value];ring

end Paper7.NativeGraphLabels
#print axioms Paper7.NativeGraphLabels.encoded
