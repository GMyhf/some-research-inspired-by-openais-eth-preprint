import Paper7.CircuitOracleAddress

/-! The unique same-oracle extension is computed by strict descent in
the *physical query length*. Expansion returns an actual adaptive raw
probe tree, retaining the raw dependencies of derived answers. -/

namespace Paper7.CircuitLanguages.Relativized
open Hidden

namespace TreeSub
variable {A B O : Type}

def replace (p : Tree A O) (lookup : A→Tree B Bool) : Tree B O :=
  match p with
  | .done v => .done v
  | .call a f => (lookup a).bind (fun b => replace (f b) lookup)

theorem value (p : Tree A O) (lookup : A→Tree B Bool) (table : B→Bool) :
    Tree.value table (replace p lookup)=Tree.value (fun a => Tree.value table (lookup a)) p := by
  induction p with
  | done => rfl
  | call a f ih =>
    rw [replace,(Tree.bind_exact ..).1]
    exact ih _

def All (ok : A→Prop) : Tree A O→Prop
  | .done _ => True
  | .call a f => ok a ∧ ∀b,All ok (f b)

theorem bind_all (ok : A→Prop) (p : Tree A O) (f : O→Tree A B) (hp : All ok p)
    (hf : ∀o,All ok (f o)) : All ok (p.bind f) := by
  induction p with
  | done v => exact hf v
  | call a k ih => exact ⟨hp.1,fun b => ih b (hp.2 b)⟩

theorem replace_all (ok : B→Prop) (p : Tree A O) (lookup : A→Tree B Bool)
    (hl : ∀a,All ok (lookup a)) : All ok (replace p lookup) := by
  induction p with
  | done => trivial
  | call a f ih => exact bind_all ok _ _ (hl a) ih

theorem congr (p : Tree A O) (ok : A→Prop) (all : All ok p) (f g : A→Bool)
    (agree : ∀a,ok a→f a=g a) : Tree.value f p=Tree.value g p := by
  induction p with
  | done => rfl
  | call a next ih => simp only [Tree.value,agree a all.1]; exact ih _ (all.2 _)

end TreeSub

structure Scheme where
  pad : Word→ℕ
  enough : ∀z,2*z.length+2≤pad z
  body : (z : Word)→Tree {a : Word // a.length<pad z} Bool

namespace Scheme
variable (P : Scheme)

theorem shorter {q z : Word} (ok : decode P.pad q=.derived z) (a : {a : Word // a.length<P.pad z}) :
    a.val.length<q.length := by
  rw [decoded_derived _ _ _ ok,derived_size _ _ (P.enough z)]
  exact a.property

def expand (q : Word) : Tree Raw Bool :=
  match _h : decode P.pad q with
  | .invalid => .done false
  | .raw x y => .call (x,y) Tree.done
  | .derived z => TreeSub.replace (P.body z) (fun a => expand a.val)
termination_by q.length
decreasing_by exact P.shorter _h _

def oracle (rawBits : Raw→Bool) (q : Word) : Bool := Tree.value rawBits (P.expand q)

theorem raw_bit (rawBits : Raw→Bool) (x y : Word) : P.oracle rawBits (raw x y)=rawBits (x,y) := by
  rw [oracle,expand,raw_roundtrip]
  rfl

theorem derived_bit (rawBits : Raw→Bool) (z : Word) : P.oracle rawBits (derived P.pad z)=
    Tree.value (fun a => P.oracle rawBits a.val) (P.body z) := by
  rw [oracle,expand,derived_roundtrip]
  exact TreeSub.value .. 

def Equation (rawBits : Raw→Bool) (f : Word→Bool) := ∀q,f q=
  match decode P.pad q with
  | .invalid => false
  | .raw x y => rawBits (x,y)
  | .derived z => Tree.value (fun a => f a.val) (P.body z)

theorem equation (rawBits : Raw→Bool) : P.Equation rawBits (P.oracle rawBits) := by
  intro q
  rw [oracle,expand]
  cases eq : decode P.pad q with
  | invalid => rfl
  | raw => rfl
  | derived => exact TreeSub.value ..

theorem unique (rawBits : Raw→Bool) (f : Word→Bool) (ok : P.Equation rawBits f) :
    f=P.oracle rawBits := by
  funext q
  induction q using (measure (fun u : Word => u.length)).wf.induction with
  | h q ih =>
    rw [ok q,P.equation rawBits q]
    split
    · rfl
    · rfl
    · rename_i z found
      congr 1
      funext a
      exact ih a.val (P.shorter found a)

theorem raw_support (Q : ℕ) (q : Word) (small : q.length≤Q) :
    TreeSub.All (fun u : Raw => (raw u.1 u.2).length≤Q) (P.expand q) := by
  induction q using (measure (fun u : Word => u.length)).wf.induction with
  | h q ih =>
    rw [expand]
    split
    · trivial
    · rename_i x y found
      exact ⟨by simpa only [decoded_raw _ _ _ _ found] using small,fun _ => trivial⟩
    · rename_i z found
      exact TreeSub.replace_all _ _ _ (fun a => ih a.val (P.shorter found a) ((P.shorter found a).le.trans small))

theorem frozen (rawBits later : Raw→Bool) (Q : ℕ)
    (agree : ∀u : Raw,(raw u.1 u.2).length≤Q→ rawBits u=later u)
    (q : Word) (short : q.length≤Q) : P.oracle rawBits q=P.oracle later q :=
  TreeSub.congr _ _ (P.raw_support Q q short) _ _ agree

end Scheme
end Paper7.CircuitLanguages.Relativized
#print axioms Paper7.CircuitLanguages.Relativized.Scheme.unique
#print axioms Paper7.CircuitLanguages.Relativized.Scheme.frozen
