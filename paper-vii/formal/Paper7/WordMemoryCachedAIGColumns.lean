import Paper7.WordMemoryCachedAIGColumnCarry
import Paper7.WordMemoryCachedAIGCompare

/-! Column addresses and the exact cached declaration sequence are
uniform arithmetic functions of the comparison width and the column. -/
namespace Paper7.WordSimulation.Bitonic.PublicAIG
open Std Std.Sat
variable {α : Type} [DecidableEq α]

def begin_ (w j : ℕ):=if j=0 then 2*w+1 else 2*w+5*j
def cin (w j : ℕ):Pin:=(if j=0 then 0 else begin_ w j-1,true)
def columns (w : ℕ):ℕ→Graph (Fin (w+w))
  | 0=>atomGraph _
  | j+1=>if j=0 then firstGraph (columns w j) (w-j) (2*w-j) else nextGraph (columns w j) (w-j) (2*w-j)

theorem first_size (G : Graph α) (a b : ℕ):(firstGraph G a b).nodes.size=G.nodes.size+4:=by
  simp [firstGraph,Graph.push,xor_size]
theorem later_size (G : Graph α) (a b : ℕ):(nextGraph G a b).nodes.size=G.nodes.size+5:=by
  simp [nextGraph,Graph.push,xor_size]

theorem before (G : Graph α) (a b u v : Pin) (smaller:u.1<a.1):
    (G.push (decl a b)).cache (decl u v)=G.cache (decl u v):=by
  rw [lookup_push,if_neg (by rintro ⟨rfl,_⟩;omega)]

theorem kept_below (G : Graph α) (a b : ℕ) (bound:a+1<G.nodes.size) (u v : Pin) (small:u.1<a):
    (firstGraph G a b).cache (decl u v)=G.cache (decl u v) ∧ (nextGraph G a b).cache (decl u v)=G.cache (decl u v):=by
  have s:u.1<G.nodes.size:=by omega
  have p:u.1<G.nodes.size-1:=by omega
  simp (disch := omega) only [firstGraph,nextGraph,xorGraph,pairA,pairB,pairX,link,finish,before,and_self]

theorem start_size (w : ℕ):(atomGraph w).nodes.size=w+1:=by simp [atomGraph]
theorem start_proper (w : ℕ):Proper (atomGraph w):=by
  refine ⟨by rw [start_size];omega,?_,fun _ _ _=>rfl⟩
  intro p;rcases p with ⟨i,neg⟩;cases i with
  | zero=>simp [Graph.const_,atomGraph]
  | succ n=>
    simp only [Graph.const_,atomGraph,List.getElem?_toArray,List.getElem?_cons_succ,List.getElem?_map]
    cases ((List.ofFn (id:Fin w→Fin w)).reverse)[n]? <;>rfl

structure Current (w j : ℕ) (G : Graph (Fin (w+w))):Prop where
  proper : Proper G
  size : G.nodes.size=begin_ w j
  unused : ∀i,j≤ i→i<w→G.cache (pairA (w-i) (2*w-i))=none ∧ G.cache (pairB (w-i) (2*w-i))=none

theorem invariant (w j : ℕ) (fit:j≤w):Current w j (columns w j):=by
  induction j with
  | zero=>refine ⟨start_proper _,?_,fun _ _ _=>⟨rfl,rfl⟩⟩;rw [columns,start_size];simp [begin_];omega
  | succ j ih=>
    let G:=columns w j;let a:=w-j;let b:=2*w-j
    have old:Current w j G:=ih (by omega)
    have h0:0<a:=by dsimp [a];omega
    have ab:a<b:=by dsimp [a,b];omega
    have bs:b<G.nodes.size:=by rw [old.size];simp only [begin_];dsimp [b];split <;>omega
    obtain ⟨ma,mb⟩:=old.unused j le_rfl (by omega)
    have bound:a+1<G.nodes.size:=by omega
    have kept (i : ℕ) (live:j+1≤ i) (room:i<w) (u v : Bool):
        (firstGraph G a b).cache (decl (w-i,u) (2*w-i,v))=G.cache (decl (w-i,u) (2*w-i,v)) ∧
        (nextGraph G a b).cache (decl (w-i,u) (2*w-i,v))=G.cache (decl (w-i,u) (2*w-i,v)):=by
      apply kept_below _ _ _ bound;change w-i<a;dsimp [a];omega
    by_cases z:j=0
    · rw [columns,if_pos z]
      obtain ⟨_,good⟩:=first_column G old.proper a b h0 ab bs ma mb
      refine ⟨good,?_,?_⟩
      · rw [first_size,old.size];simp [begin_,z]
      · intro i live room
        change (firstGraph G a b).cache (decl (w-i,true) (2*w-i,false))=none ∧ (firstGraph G a b).cache (decl (w-i,false) (2*w-i,true))=none
        rw [(kept i live room _ _).1,(kept i live room _ _).1];exact old.unused i (by omega) room
    · rw [columns,if_neg z]
      obtain ⟨_,good⟩:=later_column G old.proper a b h0 ab bs ma mb
      refine ⟨good,?_,?_⟩
      · rw [later_size,old.size];simp [begin_,z];omega
      · intro i live room
        change (nextGraph G a b).cache (decl (w-i,true) (2*w-i,false))=none ∧ (nextGraph G a b).cache (decl (w-i,false) (2*w-i,true))=none
        rw [(kept i live room _ _).2,(kept i live room _ _).2];exact old.unused i (by omega) room

end Paper7.WordSimulation.Bitonic.PublicAIG
#print axioms Paper7.WordSimulation.Bitonic.PublicAIG.invariant
