import Paper7.NativeBarrierHardPinGraph
import Mathlib.Algebra.BigOperators.Fin

/-! A literal's old occurrence counter is its port number. Its source
position and its inverse port number are both written as it is seen. -/
namespace Paper7.NativeHardPins.Sparse
open DefinitionalCNF
open scoped BigOperators
namespace Index
structure Bank (V:Type) where
  degree:V→ℕ
  slot:ℕ→ℕ
  source:V→ℕ→ℕ
  ops:ℕ

def empty : Bank V:=⟨fun _=>0,fun _=>0,fun _ _=>0,0⟩
def push [DecidableEq V] (m:Bank V) (p:ℕ) (v:V):Bank V:=
  let j:=m.degree v
  ⟨fun u=>if u=v then j+1 else m.degree u,fun i=>if i=p then j else m.slot i,
    fun u k=>if u=v ∧ k=j then p else m.source u k,m.ops+8⟩
def scan [DecidableEq V] : (n:ℕ)→(Fin n→V)→Bank V
  | 0,_=>empty
  | n+1,f=>push (scan n (fun i=>f i.castSucc)) n (f (Fin.last n))

structure Valid {V:Type} (f:Fin n→V) (m:Bank V):Prop where
  stored:(i:Fin n)→m.slot i.val<m.degree (f i) ∧ m.source (f i) (m.slot i.val)=i.val
  covered:(v:V)→(j:ℕ)→j<m.degree v→∃i:Fin n,f i=v ∧ m.slot i.val=j

theorem valid [DecidableEq V] (n:ℕ) (f:Fin n→V):Valid f (scan n f):=by
  induction n with
  | zero=>exact ⟨fun i=>i.elim0,fun _ _ h=>by change _<0 at h;omega⟩
  | succ n ih=>
    let g:=fun i:Fin n=>f i.castSucc
    let m:=scan n g;let v:=f (Fin.last n)
    have old_:Valid g m:=ih g
    change Valid f (push m n v)
    constructor
    · intro i;refine Fin.lastCases ?_ (fun k=>?_) i
      · change (push m n v).slot n<(push m n v).degree v ∧ (push m n v).source v ((push m n v).slot n)=n;simp [push]
      · have h:=old_.stored k
        change m.slot k.val<m.degree (f k.castSucc) ∧ m.source (f k.castSucc) (m.slot k.val)=k.val at h
        have kn:k.val≠n:=Nat.ne_of_lt k.isLt
        change (push m n v).slot k.val<(push m n v).degree (f k.castSucc) ∧
          (push m n v).source (f k.castSucc) ((push m n v).slot k.val)=k.val
        by_cases eq:f k.castSucc=v
        · rw [eq] at h ⊢;simp [push,kn,Nat.ne_of_lt h.1,h.2];omega
        · simp [push,kn,eq,h]
    · intro u j bound;by_cases eq:u=v
      · subst u;by_cases last:j=m.degree v
        · exact ⟨Fin.last n,rfl,by simp [push,last]⟩
        · have lt:j<m.degree v:=by have le:j<m.degree v+1:=by simpa [push] using bound
                                   omega
          obtain ⟨i,e,s⟩:=old_.covered v j lt
          exact ⟨i.castSucc,e,by change (push m n v).slot i.val=j;simp [push,Nat.ne_of_lt i.isLt,s]⟩
      · have lt:j<m.degree u:=by simpa [push,eq] using bound
        obtain ⟨i,e,s⟩:=old_.covered u j lt
        exact ⟨i.castSucc,e,by change (push m n v).slot i.val=j;simp [push,Nat.ne_of_lt i.isLt,s]⟩

theorem fetched {f:Fin n→V} {m:Bank V} (ok:Valid f m) (v:V) (j:Fin (m.degree v)):
    ∃i:Fin n,m.source v j.val=i.val ∧ f i=v ∧ m.slot i.val=j.val:=by
  obtain ⟨i,h,s⟩:=ok.covered v j j.isLt
  exact ⟨i,by simpa only [←h,←s] using (ok.stored i).2,h,s⟩

theorem operations [DecidableEq V] (n:ℕ) (f:Fin n→V):(scan n f).ops=8*n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>change (scan n (fun i=>f i.castSucc)).ops+8=_;rw [ih];omega

end Index
def size (F:CNF V):ℕ:=∑c:Fin F.length,F[c].length
def order (F:CNF V):CNFCloning.Position F ≃ Fin (size F):=finSigmaFinEquiv
def addressOwner (F:CNF V) (i:Fin (size F)):V:=CNFCloning.owner F ((order F).symm i)

def indexed [DecidableEq V] (F:CNF V):Ports F:=by
  let f:=addressOwner F;let m:=Index.scan (size F) f
  have ok:Index.Valid f m:=Index.valid _ _
  have located (v:V) (j:Fin (m.degree v)):m.source v j.val<size F:=by
    obtain ⟨i,h,_,_⟩:=Index.fetched ok v j;exact h ▸ i.isLt
  let loc (v:V) (j:Fin (m.degree v)):Fin (size F):=⟨m.source v j.val,located v j⟩
  have tag (v:V) (j:Fin (m.degree v)):f (loc v j)=v:=by
    obtain ⟨i,h,e,_⟩:=Index.fetched ok v j;exact (congrArg f (Fin.ext h)).trans e
  have ofpos (p:CNFCloning.Position F):f (order F p)=CNFCloning.owner F p:=by simp [f,addressOwner]
  refine ⟨m.degree,fun p=>⟨m.slot (order F p).val,by simpa only [←ofpos p] using (ok.stored (order F p)).1⟩,
    fun v j=>⟨(order F).symm (loc v j),tag v j⟩,?_⟩
  intro p;apply (order F).injective;rw [Equiv.apply_symm_apply];apply Fin.ext
  change m.source (CNFCloning.owner F p) (m.slot (order F p).val)=(order F p).val
  rw [←ofpos p];exact (ok.stored (order F p)).2

end Paper7.NativeHardPins.Sparse
#print axioms Paper7.NativeHardPins.Sparse.indexed
#print axioms Paper7.NativeHardPins.Sparse.Index.operations

