import Paper7.MainUniformLabelScore
import Paper7.MainUniformLabelNumbers
import Paper7.NativeDfsParameterTuple

/-! Concrete rows for the four-slot finite tests. Keys, enumerated
label words, individual table values, and the partially assigned
bank are all obtained by reading public file fields. -/
noncomputable section
namespace Paper7.MainUniform.Labels
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.BareGraph
open Numbers
open MainConditional
open scoped BigOperators

structure Table extends Instance where
  cap : ℕ
  cost_bound : ∀e v,table e v≤cap
  tests_pos : 0<tests

def expand {n:ℕ} (ds:Fin n→ℕ) (j:ℕ):ℕ:=if h:j<n then ds ⟨j,h⟩ else 0
theorem expanded {n:ℕ} (f:Fin n→ℕ) (j:Fin n):expand f j.val=f j:=dif_pos j.isLt

namespace Table
def dims (c:Table):Fin 4→ℕ:=![c.keys,c.words,c.tests,c.cap]
def keysAt (c:Table) (j:Fin (c.tests*4)):ℕ:=
  let a:=finProdFinEquiv.symm j
  (c.key a.1 a.2).val
def valuesAt (c:Table) (j:Fin (c.tests*c.words^4)):ℕ:=
  let a:=finProdFinEquiv.symm j
  c.table a.1 (finFunctionFinEquiv.symm a.2)
def keybank (c:Table):Word:=bank c.keys (c.tests*4) (expand c.keysAt)
def valuebank (c:Table):Word:=bank c.cap (c.tests*c.words^4) (expand c.valuesAt)
def file (c:Table):Word:=pair (tuple c.dims) (pair c.keybank c.valuebank)
def optionCode {p:ℕ}:Option (Fin p)→ℕ | none=>0 | some j=>j.val+1
def state (c:Table) (p:State (Fin c.keys) (Fin c.words)):Word:=bank c.words c.keys (expand (fun j=>optionCode (p j)))

theorem ix {α:Type} (s:α→Word) (C:α→Table) (src:Computes s (fun p=>(C p).file)) (k:Fin 4):
    N s (fun p=>(C p).dims k):=
  src.first.then_ (tuple_field (fun p=>(C p).dims) k).computes

theorem scoped_key {α:Type} (s:α→Word) (C:α→Table) (e:(x:α)→Fin (C x).tests) (j:Fin 4)
    (file_:Computes s (fun x=>(C x).file)) (at_:N s (fun x=>(e x).val)):
    N s (fun x=>((C x).key (e x) j).val):=by
  let pos:=fun x=>finProdFinEquiv (e x,j)
  have w:N s (fun x=>(C x).keys):=ix s C file_ 0
  have addr:N s (fun x=>(pos x).val):=plus (const s j.val) (mul (const s 4) at_)
  have same (x:α):expand (C x).keysAt (pos x).val=((C x).key (e x) j).val:=by
    rw [expanded,keysAt];simp only [pos,Equiv.symm_apply_apply]
  apply (read _ _ _ _ (fun x=>(pos x).isLt) (fun x=>by rw [same];exact ((C x).key (e x) j).isLt.le)
    w addr file_.second.first).congr
  exact fun x=>congrArg tally (same x)

theorem lookup {α:Type} (s:α→Word) (C:α→Table) (p:(x:α)→State (Fin (C x).keys) (Fin (C x).words))
    (k:(x:α)→Fin (C x).keys) (data_:Computes s (fun x=>(C x).state (p x))) (width:N s (fun x=>(C x).words))
    (key_:N s (fun x=>(k x).val)):N s (fun x=>optionCode (p x (k x))):=by
  have same (x:α):expand (fun j=>optionCode (p x j)) (k x).val=optionCode (p x (k x)):=expanded _ _
  have fit (x:α):optionCode (p x (k x))≤(C x).words:=by
    cases p x (k x) with
    | none=>exact Nat.zero_le _
    | some h=>exact h.isLt
  apply (read _ _ _ _ (fun x=>(k x).isLt) (fun x=>(same x).le.trans (fit x)) width key_ data_).congr
  exact fun x=>congrArg tally (same x)

theorem encode4 {α:Type} (s:α→Word) (P:α→ℕ) (v:(x:α)→Fin 4→Fin (P x))
    (base:N s P) (digits:∀j,N s (fun x=>(v x j).val)):N s (fun x=>(finFunctionFinEquiv (v x)).val):=by
  let t:=fun j:Fin 4=>mul (digits j) (timesPower j.val base)
  apply (plus (plus (plus (t 0) (t 1)) (t 2)) (t 3)).congr;intro x
  dsimp only;rw [finFunctionFinEquiv_apply,Fin.sum_univ_four]

theorem digit {α:Type} (s:α→Word) (P:α→ℕ) (w:(x:α)→Fin (P x^4)) (j:Fin 4)
    (nonzero:∀x,0<P x) (base:N s P) (index:N s (fun x=>(w x).val)):
    N s (fun x=>(((finFunctionFinEquiv.symm (w x)):Fin 4→Fin (P x)) j).val):=by
  exact rem_ (quot index (timesPower j.val base) (fun x=>Nat.pow_pos (nonzero x))) base nonzero

theorem cost {α:Type} (s:α→Word) (C:α→Table) (e:(x:α)→Fin (C x).tests) (v:(x:α)→Fin 4→Fin (C x).words)
    (file_:Computes s (fun x=>(C x).file)) (index:N s (fun x=>(e x).val)) (digits:∀j,N s (fun x=>(v x j).val)):
    N s (fun x=>(C x).table (e x) (v x)):=by
  let pos:=fun x=>finProdFinEquiv (e x,finFunctionFinEquiv (v x))
  have w:N s (fun x=>(C x).words):=ix s C file_ 1
  have addr:N s (fun x=>(pos x).val):=plus (encode4 s _ v w digits) (mul (timesPower 4 w) index)
  have same (x:α):expand (C x).valuesAt (pos x).val=(C x).table (e x) (v x):=by
    rw [expanded,valuesAt];simp only [pos,Equiv.symm_apply_apply]
  apply (read _ _ _ _ (fun x=>(pos x).isLt) (fun x=>(same x).le.trans ((C x).cost_bound (e x) (v x)))
    (ix s C file_ 3) addr file_.second.second).congr
  exact fun x=>congrArg tally (same x)

end Table
end Paper7.MainUniform.Labels
#print axioms Paper7.MainUniform.Labels.Table.scoped_key
#print axioms Paper7.MainUniform.Labels.Table.cost
