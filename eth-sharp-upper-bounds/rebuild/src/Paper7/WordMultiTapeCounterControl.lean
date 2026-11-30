import Paper7.WordMultiTapeCounterCode

/-! A structured finite counter program. All tests, loop back-edges and
jumps have physical time. Assembly uses contiguous blocks with explicit
continuation addresses, so a counted loop contains its body only once. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode

inductive Stmt (Z : Type) (k : ℕ) where
  | skip
  | inc (i : Fin k)
  | dec (i : Fin k)
  | emit (x : Z)
  | seq (left right : Stmt Z k)
  | cond (i : Fin k) (yes no : Stmt Z k)
  | loop (i : Fin k) (body : Stmt Z k)

namespace Stmt

def size : Stmt Z k→ℕ
  | .skip|.inc _|.dec _|.emit _=>1
  | .seq a b=>a.size+b.size
  | .cond _ a b=>1+a.size+b.size
  | .loop _ a=>1+a.size

structure Store (Z : Type) (k : ℕ) where
  reg : Fin k→ℕ
  out : List Z

def Store.atPC (s : Store Z k) (p : Q) : State Q Z k := ⟨p,s.reg,s.out⟩

inductive Does : Stmt Z k→Store Z k→ℕ→Store Z k→Prop
  | skip (s) : Does .skip s 1 s
  | inc (s) (i) : Does (.inc i) s 1 {s with reg:=update s.reg i (s.reg i+1)}
  | dec (s) (i) : Does (.dec i) s 1 {s with reg:=update s.reg i (s.reg i-1)}
  | emit (s) (x) : Does (.emit x) s 1 {s with out:=s.out++[x]}
  | seq : Does a s n t→Does b t m u→Does (.seq a b) s (n+m) u
  | yes : s.reg i=0→Does a s n t→Does (.cond i a b) s (1+n) t
  | no : s.reg i≠0→Does b s n t→Does (.cond i a b) s (1+n) t
  | stop : s.reg i=0→Does (.loop i a) s 1 s
  | again : s.reg i≠0→Does a s n t→Does (.loop i a) t m u→Does (.loop i a) s (1+n+m) u

def Installed (P : Program Q Z k) (idx : ℕ→Q) : Stmt Z k→ℕ→ℕ→Prop
  | .skip,p,r=>P (idx p)=.jump (idx r)
  | .inc i,p,r=>P (idx p)=.inc i (idx r)
  | .dec i,p,r=>P (idx p)=.dec i (idx r)
  | .emit x,p,r=>P (idx p)=.emit x (idx r)
  | .seq a b,p,r=>Installed P idx a p (p+a.size) ∧ Installed P idx b (p+a.size) r
  | .cond i a b,p,r=>P (idx p)=.ifZero i (idx (p+1)) (idx (p+1+a.size)) ∧
      Installed P idx a (p+1) r ∧ Installed P idx b (p+1+a.size) r
  | .loop i a,p,r=>P (idx p)=.ifZero i (idx r) (idx (p+1)) ∧ Installed P idx a (p+1) p

theorem branching (P : Program Q Z k) (s : Store Z k) (p : Q) (i : Fin k) (a b : Q)
    (op : P p=.ifZero i a b) : eval P (s.atPC p) 1=s.atPC (if s.reg i=0 then a else b) := by
  simp [eval,tick,Store.atPC,op]

theorem sound {c : Stmt Z k} {s t : Store Z k} (h : Does c s n t) (P : Program Q Z k) (idx : ℕ→Q) (p r : ℕ)
    (placed : Installed P idx c p r) : eval P (s.atPC (idx p)) n=t.atPC (idx r) := by
  induction h generalizing p r with
  | skip s=>simp [eval,Store.atPC,tick,show P (idx p)=_ from placed]
  | inc s i=>simp [eval,Store.atPC,tick,show P (idx p)=_ from placed]
  | dec s i=>simp [eval,Store.atPC,tick,show P (idx p)=_ from placed]
  | emit s x=>simp [eval,Store.atPC,tick,show P (idx p)=_ from placed]
  | seq _ _ ha hb=>
    rw [eval_add,ha _ _ placed.1,hb _ _ placed.2]
  | yes ez _ ih=>
    obtain ⟨op,a,_⟩:=placed
    rw [eval_add,branching P _ _ _ _ _ op,if_pos ez]
    exact ih _ _ a
  | no ez _ ih=>
    obtain ⟨op,_,b⟩:=placed
    rw [eval_add,branching P _ _ _ _ _ op,if_neg ez]
    exact ih _ _ b
  | stop ez=>
    rw [branching P _ _ _ _ _ placed.1,if_pos ez]
  | again nz _ _ ha hb=>
    obtain ⟨op,body⟩:=placed
    rw [eval_add,eval_add,branching P _ _ _ _ _ op,if_neg nz,ha _ _ body,hb _ _ ⟨op,body⟩]

end Stmt
end Paper7.WordSimulation.MultiTape.CounterCode
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.sound
