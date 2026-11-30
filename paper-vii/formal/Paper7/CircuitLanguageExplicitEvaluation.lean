import Paper7.CircuitLanguageExplicitProgram

namespace Paper7.CircuitLanguages.Preparation.ExplicitFile
open CircuitEncoding ExplicitGate NativeBinary WordSimulation.MultiTape.BooleanTree

def answer (s : Shape ℕ) (raw : ℤ→Bool):Bool:=
  let l:=layout s
  let p:=ExplicitAddress.numeric raw l.out s.B
  let body:=decode s.w (source raw s.g s.B l.table) s.g
  ((do let t←body;let o←Code.wire s.w s.g p;return env t (ResidueSlices.rawBits raw l.assignment s.w) o):Option Bool).getD false

theorem answer_iff (s : Shape ℕ) (raw : ℤ→Bool):
    let l:=layout s
    answer s raw=true ↔ ∃(t : Table s.w s.g) (o : Wire (Fin s.w) s.g),
      decode s.w (source raw s.g s.B l.table) s.g=some t ∧
      Code.wire s.w s.g (ExplicitAddress.numeric raw l.out s.B)=some o ∧
      env t (ResidueSlices.rawBits raw l.assignment s.w) o=true:=by
  dsimp only [answer]
  cases h:decode s.w (source raw s.g s.B (layout s).table) s.g <;>
    cases o:Code.wire s.w s.g (ExplicitAddress.numeric raw (layout s).out s.B) <;>simp

theorem decode_congr (w : ℕ) (R S : ℕ→Record) (i : ℕ) (same : ∀ j < i, R j=S j):decode w R i=decode w S i:=by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [decode,decode,ih (fun j h=>same j (by omega)),same i (by omega)]

theorem answer_stable (s : Shape ℕ) (m p : ℤ→Bool) (N : ℕ)
    (same : agree N p m) (cap : (layout s).assignment+s.w≤N):answer s p=answer s m:=by
  let l:=layout s
  have edge : l.table+s.g*(6+2*s.B)+s.B=l.assignment:=(dimensions s).2.1
  have loc : l.out=l.table+s.g*(6+2*s.B):=rfl
  change l.assignment+s.w≤N at cap
  have table : decode s.w (source p s.g s.B l.table) s.g=decode s.w (source m s.g s.B l.table) s.g:=by
    apply decode_congr;intro j hj
    apply fetch_stable m p N _ _ same
    have end_:=span l.table s.g j s.B hj;omega
  have addr:=ExplicitStack.number_stable l.out s.B N p m same (by omega)
  have data_ : ResidueSlices.rawBits p l.assignment s.w=ResidueSlices.rawBits m l.assignment s.w:=by
    funext i;apply same;have:=i.isLt;omega
  unfold answer
  change ((do let t←decode s.w (source p s.g s.B l.table) s.g;let o←Code.wire s.w s.g (ExplicitAddress.numeric p l.out s.B)
              return env t (ResidueSlices.rawBits p l.assignment s.w) o):Option Bool).getD false=_
  rw [table,addr,data_]

theorem evaluated (s : Shape ℕ) (raw : ℤ→Bool) (base : ℕ) (cap : (layout s).assignment+s.w≤base):
    let l:=layout s
    let p:=ExplicitAddress.numeric raw l.out s.B
    let m:=trial s.w s.g s.B base l.assignment l.table raw s.g
    ((decide (p<s.w+s.g) && namedBit m l.assignment base s.w s.g p) && current m base s.g)=answer s raw:=by
  let l:=layout s
  let p:=ExplicitAddress.numeric raw l.out s.B
  let m:=trial s.w s.g s.B base l.assignment l.table raw s.g
  let P:=decode s.w (source raw s.g s.B l.table) s.g
  let out:=Code.wire s.w s.g p
  have edge : l.table+s.g*(6+2*s.B)+s.B=l.assignment:=(dimensions s).2.1
  change l.assignment+s.w≤base at cap
  have model:=state raw s.w s.g s.B base l.assignment l.table cap (by omega) s.g le_rfl
  change State _ _ _ _ _ m P at model
  have good : current m base s.g=P.isSome:=model.2.1
  change ((decide (p<s.w+s.g) && namedBit m l.assignment base s.w s.g p) && current m base s.g)=
    ((do let t←P;let o←out;return env t (ResidueSlices.rawBits raw l.assignment s.w) o):Option Bool).getD false
  have declared:out.isSome=decide (p<s.w+s.g):=wire_some .. 
  rw [good,←declared]
  cases hp:P with
  | none=>simp
  | some t=>cases ho:out with
    | none=>simp
    | some o=>
      have index_:=wire_index p (show Code.wire s.w s.g p=some o from ho)
      have bit:=address s.w s.g l.assignment base _ m model t hp o
      rw [index_] at bit
      simpa using bit

end Paper7.CircuitLanguages.Preparation.ExplicitFile
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitFile.evaluated

