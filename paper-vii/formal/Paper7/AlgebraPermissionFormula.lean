import Paper7.AlgebraSourceCNFGraph
import Paper7.HamiltonianPorts

/-! Ordinary positive and negative permissions are separate real
variables. Each supplied bit is the sign on one real unary clause.
The second clause at its variable is the fixed unconditional literal
implication. All supplied bits share their original incidence list. -/

namespace Paper7.OrdinaryPermissions

open DefinitionalCNF
open scoped Classical BigOperators

variable {V E I:Type} [Fintype I]

noncomputable def enumerate (f:I→CNF V) : CNF V :=
  (List.ofFn (fun i:Fin (Fintype.card I)=>f ((Fintype.equivFin I).symm i))).flatten

theorem forall_blocks (f:I→CNF V) (x:V→Bool) : Holds (enumerate f) x ↔ ∀i,Holds (f i) x := by
  classical
  constructor
  · intro h i c hc
    apply h
    apply List.mem_flatten.mpr
    exact ⟨f i,List.mem_ofFn.mpr ⟨(Fintype.equivFin I) i,by simp⟩,hc⟩
  · intro h c hc
    obtain ⟨t,ht,hc⟩:=List.mem_flatten.mp hc
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ht
    exact h _ _ hc

def gates (q:V) (i:I) (wanted sign:Bool) : CNF (V⊕I) :=
  [[(.inr i,sign)],[(.inl q,!wanted),(.inr i,true)]]

omit [Fintype I] in
theorem literal_gates (q:V) (i:I) (w s:Bool) (z:V⊕I→Bool) :
    Holds (gates q i w s) z ↔ z (.inr i)=s ∧ (z (.inl q)=w→z (.inr i)=true) := by
  cases hu:z (.inr i) <;> cases hx:z (.inl q) <;> cases w <;> cases s <;>
    simp [gates,Holds,clauseValue,literalValue,hu,hx]

noncomputable def add (F:CNF V) (q:I→V) (wanted sign:I→Bool) : CNF (V⊕I) :=
  rename Sum.inl F ++ enumerate (fun i=>gates (q i) i (wanted i) (sign i))

def allowed (q:I→V) (w s:I→Bool) (x:V→Bool) := ∀i,x (q i)=w i→s i=true

theorem add_iff (F:CNF V) (q:I→V) (w s:I→Bool) (z:V⊕I→Bool) :
    Holds (add F q w s) z ↔ Holds F (z ∘ Sum.inl) ∧ (∀i,z (.inr i)=s i) ∧ allowed q w s (z ∘ Sum.inl) := by
  rw [add,holds_append,holds_rename,forall_blocks]
  simp_rw [literal_gates]
  constructor
  · rintro ⟨base,h⟩;exact ⟨base,fun i=>(h i).1,fun i hi=>((h i).1).symm.trans ((h i).2 hi)⟩
  · rintro ⟨base,hs,h⟩;exact ⟨base,fun i=>⟨hs i,fun hi=>(hs i).trans (h i hi)⟩⟩

def model {A:Type} (F:CNF A) := {x:A→Bool // Holds F x}

noncomputable def pinned (F:CNF V) (q:I→V) (w s:I→Bool) :
    model (add F q w s) ≃ {x:model F // allowed q w s x.val} where
  toFun z:=⟨⟨z.val ∘ Sum.inl,((add_iff ..).mp z.property).1⟩,((add_iff ..).mp z.property).2.2⟩
  invFun x:=⟨Sum.elim x.val.val s,(add_iff ..).mpr ⟨x.val.property,fun _=>rfl,x.property⟩⟩
  left_inv z:=by apply Subtype.ext;funext j;cases j with
                 | inl v =>rfl
                 | inr i =>exact (((add_iff ..).mp z.property).2.1 i).symm
  right_inv _:=rfl

def incidences (F:CNF V) := F.map (List.map Prod.fst)
def lengthSum (F:CNF V) := (F.map List.length).sum

theorem fixed_shape (F:CNF V) (q:I→V) (w s t:I→Bool) :
    incidences (add F q w s)=incidences (add F q w t) := by
  simp [incidences,add,enumerate,List.map_flatten,List.map_ofFn,Function.comp_def,gates]

theorem pin_cost (F:CNF V) (q:I→V) (w s:I→Bool) :
    lengthSum (add F q w s)=lengthSum F+3*Fintype.card I := by
  simp [lengthSum,add,rename,enumerate,List.map_flatten,List.map_ofFn,Function.comp_def,gates,Nat.mul_comm]

abbrev Pin (E:Type) (k:ℕ) := E ⊕ E×Fin k

def arc {k:ℕ} : Pin E k→E:=Sum.elim id Prod.fst
def wanted {k:ℕ} : Pin E k→Bool:=Sum.elim (fun _=>false) (fun _=>true)
def bits {k:ℕ} (neg:E→Bool) (pos:E→Fin k→Bool) : Pin E k→Bool:=Sum.elim neg (fun p=>pos p.1 p.2)

theorem positives {k:ℕ} (m:E→V) (pos:E→Fin k→Bool) (x:V→Bool) :
    allowed (m ∘ arc) wanted (bits (fun _=>true) pos) x ↔ ∀e,x (m e)=true→∀j,pos e j=true := by
  constructor
  · intro h e he j;exact h (.inr (e,j)) he
  · intro h i he;rcases i with e|⟨e,j⟩
    · rfl
    · exact h e he j

theorem pin (j:Fin k) (m:E→V) (z:E→Bool) (x:V→Bool) :
    allowed (m ∘ arc) wanted (bits (fun e=>!(z e)) (fun e i=>if i=j then z e else true)) x ↔
    ∀e,x (m e)=z e := by
  constructor
  · intro h e
    have h0:=h (.inl e);have h1:=h (.inr (e,j))
    change (x (m e)=false→(!(z e))=true) at h0
    change (x (m e)=true→(if j=j then z e else true)=true) at h1
    cases hh:x (m e) <;> cases hq:z e <;> simp_all
  · intro h i;rcases i with e|⟨e,k⟩
    · change x (m e)=false→(!(z e))=true;rw [h];simp
    · change x (m e)=true→(if k=j then z e else true)=true;rw [h];intro hh;simp [hh]

#print axioms add_iff
#print axioms pinned
#print axioms fixed_shape
#print axioms pin_cost
#print axioms positives
#print axioms pin

end Paper7.OrdinaryPermissions
