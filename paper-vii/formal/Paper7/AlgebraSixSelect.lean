import Paper7.AlgebraSixPhysical
import Paper7.AlgebraMixedDraw
import Paper7.AlgebraCopyCuts

/-! Greedy realization of any two dense sets of genuine loopless arc
permissions as the disjoint designated arcs of six-slot blocks. -/

namespace Paper7.SixSelect
open Finset SixSwitch
open scoped Classical BigOperators
variable {N:ℕ}
abbrev Edge (N:ℕ):=CopyCuts.Edge N

def pairs (A:Finset (Edge N)):Finset (Fin N×Fin N):=A.map (Function.Embedding.subtype _)

theorem fresh_arc (U:Finset (Fin N)) (A:Finset (Edge N)) (enough:2*U.card*N<A.card):
    ∃e∈A,e.val.1∉U ∧ e.val.2∉U:=by
  have count:=MixedDraw.cost U (pairs A)
  rw [pairs,card_map,Fintype.card_fin] at count
  have pos:0<(MixedDraw.available U (pairs A)).card:=by
    change A.card≤(MixedDraw.available U (pairs A)).card+2*U.card*N at count
    omega
  obtain ⟨p,hp⟩:=card_pos.mp pos
  obtain ⟨pA,pL,pR⟩:=(MixedDraw.mem_available ..).mp hp
  obtain ⟨e,he,ep⟩:=mem_map.mp pA
  exact ⟨e,he,(congrArg Prod.fst ep).symm ▸ pL,(congrArg Prod.snd ep).symm ▸ pR⟩

def used {k:ℕ} (port:Fin k×Fin 6 ↪ Fin N):Finset (Fin N):=univ.map port

theorem used_size {k:ℕ} (port:Fin k×Fin 6 ↪ Fin N):(used port).card=6*k:=by simp [used,Nat.mul_comm]

theorem fresh_vertex (U:Finset (Fin N)) (room:U.card<N):∃v:Fin N,v∉U:=by
  by_contra! no;have e:U=univ:=eq_univ_of_forall no;rw [e,card_univ,Fintype.card_fin] at room;omega

structure Layout (k:ℕ) (A B:Finset (Edge N)) where
  port:Fin k×Fin 6 ↪ Fin N
  red:∀b,∃e∈A,e.val=(port (b,1),port (b,2))
  blue:∀b,∃e∈B,e.val=(port (b,4),port (b,3))

theorem select_block (U:Finset (Fin N)) (A B:Finset (Edge N))
    (available:U.card+6≤N) (left:2*(U.card+2)*N<A.card) (right:2*(U.card+2)*N<B.card):
    ∃q:Fin 6 ↪ Fin N,(∀i,q i∉U) ∧ (∃e∈A,e.val=(q 1,q 2)) ∧ ∃e∈B,e.val=(q 4,q 3):=by
  obtain ⟨e,he,eu,ev⟩:=fresh_arc U A (by nlinarith only [left])
  let Ue:=MixedDraw.extend U e.val
  have sz:Ue.card≤U.card+2:=(card_insert_le ..).trans (Nat.add_le_add_right (card_insert_le ..) 1)
  obtain ⟨f,hf,fu,fv⟩:=fresh_arc Ue B ((Nat.mul_le_mul_right N (Nat.mul_le_mul_left 2 sz)).trans_lt right)
  let Uf:=MixedDraw.extend Ue f.val
  have szf:Uf.card≤Ue.card+2:=(card_insert_le ..).trans (Nat.add_le_add_right (card_insert_le ..) 1)
  obtain ⟨a,ha⟩:=fresh_vertex Uf (by omega)
  obtain ⟨d,hd⟩:=fresh_vertex (insert a Uf) (by have:=card_insert_le a Uf;omega)
  have ed:e.val.1≠e.val.2:=of_decide_eq_true e.property
  have fd:f.val.1≠f.val.2:=of_decide_eq_true f.property
  simp only [Uf,Ue,MixedDraw.extend,mem_insert,not_or] at fu fv ha hd
  let q:Fin 6→Fin N:=![a,e.val.1,e.val.2,f.val.2,f.val.1,d]
  have inj:Function.Injective q:=by
    intro i j eq;fin_cases i <;> fin_cases j <;> simp [q] at eq ⊢ <;> grind
  refine ⟨⟨q,inj⟩,?_,⟨e,he,rfl⟩,⟨f,hf,rfl⟩⟩
  intro i;fin_cases i <;> simp [q] <;> tauto

def prepend {k:ℕ} (old:Fin k×Fin 6 ↪ Fin N) (q:Fin 6 ↪ Fin N) (fresh:∀i,q i∉used old):
    Fin (k+1)×Fin 6 ↪ Fin N where
  toFun p:=Fin.cases (q p.2) (fun b=>old (b,p.2)) p.1
  inj':=by
    rintro ⟨b,i⟩ ⟨c,j⟩
    refine Fin.cases ?_ (fun b=>?_) b <;> refine Fin.cases ?_ (fun c=>?_) c
    · intro eq;exact Prod.ext rfl (q.injective eq)
    · intro eq;change q i=old (c,j) at eq;exact (fresh i (mem_map.mpr ⟨(c,j),mem_univ _,eq.symm⟩)).elim
    · intro eq;change old (b,i)=q j at eq;exact (fresh j (mem_map.mpr ⟨(b,i),mem_univ _,eq⟩)).elim
    · intro eq;exact congrArg (fun p:Fin k×Fin 6=>(p.1.succ,p.2)) (old.injective eq)

theorem layout (k:ℕ) (A B:Finset (Edge N)) (fit:6*k≤N)
    (left:2*(6*k+2)*N<A.card) (right:2*(6*k+2)*N<B.card) : Nonempty (Layout k A B):=by
  induction k with
  | zero=>exact ⟨⟨⟨fun p=>Fin.elim0 p.1,fun x=>Fin.elim0 x.1⟩,fun b=>Fin.elim0 b,fun b=>Fin.elim0 b⟩⟩
  | succ k ih=>
    obtain ⟨old⟩:=ih (by omega) (by nlinarith only [left]) (by nlinarith only [right])
    have sz:=used_size old.port
    obtain ⟨q,fresh,r,b⟩:=select_block (used old.port) A B (by omega) (by rw [sz];nlinarith only [left])
      (by rw [sz];nlinarith only [right])
    refine ⟨⟨prepend old.port q fresh,?_,?_⟩⟩
    · exact Fin.cases r (fun j=>old.red j)
    · exact Fin.cases b (fun j=>old.blue j)

theorem dense_layout (S:ℕ) (pos:0<S) (room:128*S≤N) (A B:Finset (Edge N))
    (red:N*(N-1)≤4*S*A.card) (blue:N*(N-1)≤4*S*B.card) : Nonempty (Layout (N/(128*S)) A B):=by
  let k:=N/(128*S)
  have budget:(128*S)*k≤N:=Nat.mul_div_le _ _
  have sk:k≤S*k:=Nat.le_mul_of_pos_left _ pos
  have d:8*S*(6*k+2)<N-1:=by
    have h:N-1+1=N:=by omega
    nlinarith only [budget,room,h,pos]
  have npos:0<N:=by nlinarith only [room,pos]
  have enough (s:ℕ) (h:N*(N-1)≤4*S*s) : 2*(6*k+2)*N<s:=by
    apply Nat.lt_of_mul_lt_mul_left (a:=4*S)
    calc
      4*S*(2*(6*k+2)*N)=(8*S*(6*k+2))*N:=by ring
      _<(N-1)*N:=Nat.mul_lt_mul_of_pos_right d npos
      _≤_:=by simpa [Nat.mul_comm N (N-1)] using h
  exact layout k A B (by nlinarith only [sk,budget]) (enough _ red) (enough _ blue)

#print axioms select_block
#print axioms layout
#print axioms dense_layout
end Paper7.SixSelect
