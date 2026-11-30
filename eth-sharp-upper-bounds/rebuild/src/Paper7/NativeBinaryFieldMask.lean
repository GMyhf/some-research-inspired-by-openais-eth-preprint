import Paper7.NativeBinaryCopy

/-! Mask every bit of an actual source field by one actual control
bit. Sources and control may lie on either side of the new field. -/
namespace Paper7.NativeBinaryFieldMask
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def code (h a flag dest:ℕ):List Row:=mapRows h (fun i=>a+i) (fun _=>flag) dest (· && ·)
def codeT (h a flag dest:Term k):Family k:=
  mapTemplate h (a.up.plus (.var (Fin.last k))) flag.up dest (· && ·)

theorem value (h a flag dest:ℕ) (m:ℤ→Bool) (source:a+h≤dest ∨ dest+h≤a)
    (flagfit:flag<dest ∨ dest+h≤flag):
    let out:=rows 0 m (code h a flag dest)
    (∀j:ℕ,(j<dest ∨ dest+h≤j) → out j=m j) ∧
      view out dest h=if m flag then view m a h else List.replicate h false:=by
  dsimp only
  refine ⟨fun j away=>map_outside h _ _ dest _ m j away,?_⟩
  rw [code,map_disjoint h _ _ dest _ m (fun i hi=>by omega) (fun _ _=>flagfit)]
  cases bit:m flag
  · simp only [Bool.and_false,Bool.false_eq_true,if_false,List.ofFn_const]
  · simp only [Bool.and_true,if_true,view_ofFn]

theorem printed (h a flag dest:Term k) (v:Fin k→ℕ):
    (codeT h a flag dest).rows v=code (h.eval v) (a.eval v) (flag.eval v) (dest.eval v):=by
  simp only [codeT,map_template,Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last,code]

#print axioms value
end Paper7.NativeBinaryFieldMask
